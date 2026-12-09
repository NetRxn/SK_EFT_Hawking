"""Scoped native text parser and backwards Pauli-frame map (stdlib).
Only the comparator imports Stim, after the source inventory is computed.
"""
import argparse, collections, hashlib, itertools, json, re
from decimal import Decimal
from pathlib import Path

SUPPORTED = {'R','RX','M','MX','CX','X_ERROR','Z_ERROR','DEPOLARIZE1',
             'DEPOLARIZE2','TICK','DETECTOR','OBSERVABLE_INCLUDE'}
NOISE = {'X_ERROR': (1,), 'Z_ERROR': (2,), 'DEPOLARIZE1': (1,2,3)}

def parse(src):
    stack = [([], 1)]
    for line in src.splitlines():
        line = line.split('#')[0].strip()
        if not line: continue
        if line == '}':
            assert len(stack)>1
            body,n = stack.pop()
            stack[-1][0].extend(body*n)
            continue
        repeat = re.fullmatch(r'REPEAT (\d+) \{',line)
        if repeat:
            n=int(repeat[1]); assert 0<n<=1000
            stack.append(([],n)); continue
        m=re.fullmatch(r'([A-Z0-9_]+)(?:\(([^()]*)\))?(?:\s+(.*))?',line)
        assert m and m[1] in SUPPORTED, line
        op,arg,tail=m.groups()
        targets=tuple((tail or '').split())
        if op in {'DETECTOR','OBSERVABLE_INCLUDE'}:
            assert targets and all(re.fullmatch(r'rec\[-[1-9]\d*\]',v) for v in targets)
            ts=tuple(int(v[4:-1]) for v in targets)
            if op=='DETECTOR':
                if arg is not None: assert all(Decimal(z).is_finite() for z in arg.split(','))
                val=None
            else:
                assert arg and re.fullmatch(r'\d+',arg)
                val=int(arg)
        elif op=='TICK':
            assert not targets and arg is None; ts=();val=None
        else:
            assert targets and all(re.fullmatch(r'\d+',v) for v in targets)
            ts=tuple(map(int,targets))
            if op in NOISE or op=='DEPOLARIZE2' or op in {'M','MX'} and arg is not None:
                assert arg is not None and 0<Decimal(arg)<1
                val=Decimal(arg)
            else: assert arg is None; val=None
            if op in {'CX','DEPOLARIZE2'}: assert len(ts)%2==0 and all(a!=b for a,b in zip(ts[::2],ts[1::2]))
        stack[-1][0].append((op,val,ts))
    assert len(stack)==1
    return stack[0][0]

def inventory(src, *, drop=None):
    seq=parse(src)
    n=1+max(q for op,_,ts in seq if op not in {'DETECTOR','OBSERVABLE_INCLUDE'} for q in ts)
    nd=sum(op=='DETECTOR' for op,_,_ in seq)
    no=1+max((v for op,v,_ in seq if op=='OBSERVABLE_INCLUDE'), default=-1)
    record=[]; d=0
    for op,val,ts in seq:
        if op in {'M','MX'}: record.extend([0]*len(ts))
        elif op in {'DETECTOR','OBSERVABLE_INCLUDE'}:
            k=d if op=='DETECTOR' else nd+val
            for j in ts:
                assert -len(record)<=j<0
                record[j]^=1<<k
            d += op=='DETECTOR'
    x=[0]*n;z=[0]*n;i=len(record); events=collections.Counter();perop=collections.Counter()
    def push(v):
        perop[op]+=1; events[v]+=1
    for op,val,ts in reversed(seq):
        if op in {'M','MX'}:
            for q in reversed(ts):
                i-=1; m=record[i]
                if val is not None: push(m)
                if op=='M': x[q]^=m
                else: z[q]^=m
        elif op in {'R','RX'}:
            for q in ts: x[q]=z[q]=0
        elif op=='CX':
            for a,b in reversed(list(zip(ts[::2],ts[1::2]))):
                x[a]^=x[b]; z[b]^=z[a]
        elif op in NOISE or op=='DEPOLARIZE2':
            for a,b in (zip(ts[::2],ts[1::2]) if op=='DEPOLARIZE2' else ((q,None) for q in ts)):
                def choices(q):
                    return (0,x[q],z[q],x[q]^z[q])
                aa=choices(a)
                if b is None:
                    for p in NOISE[op]:
                        if drop!=(op,p):push(aa[p])
                else:
                    bb=choices(b)
                    for p,q in itertools.product(range(4),repeat=2):
                        if (p or q) and drop!=(op,4*p+q):push(aa[p]^bb[q])
    assert i==0
    return n,nd,no,events,perop
