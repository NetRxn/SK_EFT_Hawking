from pathlib import Path
from collections import defaultdict
from itertools import product
import hashlib
import sys
source_blobs={'x':'e779021b54bd3d464bfcc191ca8b2ac6407fd4a8','z':'52ade463b4d6b1bcd3d3c66033da28f971961759'}

def read_ops(src):
    stack=[(1,[])]; legal={'R','RX','CX','M','MX','TICK','DETECTOR','OBSERVABLE_INCLUDE','X_ERROR','Z_ERROR','DEPOLARIZE1','DEPOLARIZE2'}
    for raw in src.splitlines():
        line=raw.partition('#')[0].strip()
        if not line: continue
        if line=='}':
            reps, inner=stack.pop(); stack[-1][1].extend(inner*reps); continue
        if line.startswith('REPEAT '):
            name,count,brace=line.split(); assert brace=='{' and int(count)>0; stack.append((int(count),[])); continue
        header,*items=line.split(); op,sep,arg=header.partition('(')
        assert op in legal and (not sep or arg.endswith(')'))
        parsed=(tuple(int(t[5:-1]) for t in items) if op in {'DETECTOR','OBSERVABLE_INCLUDE'} else tuple(map(int,items)))
        stack[-1][1].append((op,arg[:-1] if sep else None,parsed))
    assert len(stack)==1
    return stack[0][1]

def impulse_pool(schedule):
    x=[0]*213;z=[0]*213;source_count=0;addresses=[];record=[];detector=[];logical=[0]*10
    def impulse(instruction, group, alternative):
        nonlocal source_count
        addresses.append((instruction, group, alternative))
        flag=1<<source_count;source_count+=1;return flag
    def inject(q,pauli,flag):
        if pauli&1: x[q]^=flag
        if pauli&2: z[q]^=flag
    for instruction,(op,param,qubits) in enumerate(schedule):
        if op in {'R','RX'}:
            for q in qubits: x[q]=z[q]=0
        elif op=='CX':
            for a,b in zip(qubits[::2],qubits[1::2]): x[b]^=x[a];z[a]^=z[b]
        elif op in {'M','MX'}:
            for group,q in enumerate(qubits): record.append((x[q] if op=='M' else z[q]) ^ (0 if param is None else impulse(instruction, group, 0)))
        elif op in {'DETECTOR','OBSERVABLE_INCLUDE'}:
            value=0
            for t in qubits: value^=record[-t]
            if op=='DETECTOR': detector.append(value)
            else: logical[int(param)]^=value
        elif op=='DEPOLARIZE2':
            for group,(a,b) in enumerate(zip(qubits[::2],qubits[1::2])):
                for pa,pb in product(range(4),repeat=2):
                    if pa or pb:
                        flag=impulse(instruction, group, 4*pa+pb);inject(a,pa,flag);inject(b,pb,flag)
        elif op!='TICK':
            choices={'X_ERROR':(1,),'Z_ERROR':(2,),'DEPOLARIZE1':(1,2,3)}[op]
            for group,q in enumerate(qubits):
                for pa in choices: inject(q,pa,impulse(instruction, group, pa))
    assert len(detector)==750 and source_count==45960
    output=[0]*source_count
    for i,block in enumerate(detector+logical):
        while block:
            b=block&-block;output[b.bit_length()-1]|=1<<i;block^=b
    return [(*address, v & ((1<<750)-1), v>>750) for address,v in zip(addresses, output)]


if __name__ == '__main__':
    root = Path(sys.argv[1])
    output = Path(sys.argv[2])
    for basis in ('x', 'z'):
        raw = (root / f'qec_30_10_5_{basis}.stim').read_bytes()
        assert hashlib.sha1(f'blob {len(raw)}\0'.encode() + raw).hexdigest() == source_blobs[basis]
        rows = impulse_pool(read_ops(raw.decode()))
        assert len(rows) == 45960 and len({r[:3] for r in rows}) == len(rows)
        path = output / f'{basis}.ordered'
        path.write_text(''.join(' '.join(map(str, row)) + '\n' for row in rows))
        print(basis, len(rows), hashlib.sha256(path.read_bytes()).hexdigest(), flush=True)
