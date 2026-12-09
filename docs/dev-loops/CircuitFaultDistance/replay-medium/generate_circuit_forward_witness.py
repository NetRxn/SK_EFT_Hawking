"""Translate the two pinned source schedules for exact Lean witness replay."""
import hashlib
import sys
from pathlib import Path
from circuit_event_inventory import parse

FROZEN = {
    'x': ('e779021b54bd3d464bfcc191ca8b2ac6407fd4a8', [15, 18, 21, 24, 27], 'MX', 224),
    'z': ('52ade463b4d6b1bcd3d3c66033da28f971961759', [1, 6, 7, 21, 27], 'M', 210),
}
ONE = {'X_ERROR': '.xError', 'Z_ERROR': '.zError', 'DEPOLARIZE1': '.depolarizeOne'}
PAIR = {'CX': '.cx', 'DEPOLARIZE2': '.depolarizeTwo'}


def lean_list(items):
    return '[' + ', '.join(map(str, items)) + ']'


def translate(instruction):
    op, value, targets = instruction
    if op in {'R', 'RX'}:
        return f'.reset .{"x" if op == "RX" else "z"} {lean_list(targets)}'
    if op in {'M', 'MX'}:
        return f'.measure .{"x" if op == "MX" else "z"} {str(value is not None).lower()} {lean_list(targets)}'
    if op in PAIR:
        return f'{PAIR[op]} {lean_list(f"pair{a}_{b}" for a,b in zip(targets[::2],targets[1::2]))}'
    if op in ONE:
        return f'{ONE[op]} {lean_list(targets)}'
    if op == 'DETECTOR':
        return f'.detector {lean_list(-k for k in targets)}'
    if op == 'OBSERVABLE_INCLUDE':
        return f'.observableInclude {value} {lean_list(-k for k in targets)}'
    if op == 'TICK':
        return '.tick'
    raise ValueError(instruction)


def generate(side, source_dir, output_dir):
    blob, qubits, gate, mask = FROZEN[side]
    raw = (source_dir / f'qec_30_10_5_{side}.stim').read_bytes()
    assert hashlib.sha1(f'blob {len(raw)}\0'.encode() + raw).hexdigest() == blob
    instructions = parse(raw.decode())
    assert len(instructions) == 1104
    pairs = sorted({(a,b) for op,_,ts in instructions if op in PAIR for a,b in zip(ts[::2],ts[1::2])})
    final = {}
    for i, (op, prob, targets) in enumerate(instructions):
        if op in {'M', 'MX'}:
            for group, q in enumerate(targets):
                final[q] = (i, group, op, prob)
    head = f'ActualCircuitWitness{side.upper()}'
    out = ['import SKEFTHawking.FaultTolerance.CircuitFaultForward', '', f'namespace {head}',
           'open SKEFTHawking.FaultTolerance.CircuitFaultDistance',
           'set_option maxRecDepth 16384', 'set_option maxHeartbeats 2000000', '']
    out += [f'private def pair{a}_{b} : QubitPair := ⟨{a}, {b}, by decide⟩' for a,b in pairs]
    chunks = []
    for start in range(0, len(instructions), 48):
        name = f'chunk{start//48}'
        chunks.append(name)
        out += [f'private def {name} : List ExpandedInstruction := [',
                ',\n'.join('  '+translate(item) for item in instructions[start:start+48]), ']', '']
    out += ['private def schedule : List ExpandedInstruction :=', '  '+' ++\n  '.join(chunks), '']
    for j, q in enumerate(qubits):
        i, group, op, prob = final[q]
        assert i == 343 and op == gate and str(prob) == '0.001'
        out.append(f'private def readout{j} : SourceOccurrence := ⟨⟨⟨{i}, {group}⟩, 0⟩, .readoutFlip .{side} {q}⟩')
    out += ['', 'private def selected : List SourceOccurrence := ' + lean_list(f'readout{i}' for i in range(5))]
    proof = '''private def boundSignature (fault : SourceOccurrence) : Signature :=
  (forwardSignature schedule fault).getD ⟨0, 0⟩

private def witnessEvents : List Event :=
  selected.map fun fault => ⟨fault.source, boundSignature fault⟩

private theorem locations_admitted : selected.all (matchesSourceOccurrence schedule) = true := by
  decide +kernel

private theorem events_distinct :
    (witnessEvents.map (fun event => event.source.location)).Nodup := by decide +kernel

private theorem combined_parity : parity witnessEvents = ⟨0, __OBSERVABLE__⟩ := by decide +kernel

theorem typedScheduleWeightFive :
    ∃ witness, LogicalFault (sourceContract schedule boundSignature) witness ∧ witness.length = 5 := by
  refine ⟨witnessEvents, ⟨⟨?_, events_distinct⟩, ?_⟩, by decide +kernel⟩
  · intro event hevent
    obtain ⟨fault, hf, rfl⟩ := List.mem_map.mp hevent
    apply mem_sourceContract_iff.mpr
    exact ⟨fault, matchesSourceOccurrence_iff.mp (List.all_eq_true.mp locations_admitted fault hf), rfl⟩
  · rw [combined_parity]
    decide +kernel

#print axioms typedScheduleWeightFive
'''
    out += [proof.replace('__OBSERVABLE__', str(mask)).rstrip(), f'end {head}', '']
    dest = output_dir / f'Medium{side.upper()}TypedWeightFive.lean'
    data = '\n'.join(out).encode()
    dest.write_bytes(data)
    print(side, len(instructions), len(pairs), hashlib.sha256(data).hexdigest(), flush=True)


if __name__ == '__main__':
    source_dir, output_dir = map(Path, sys.argv[1:3])
    for basis in ('x', 'z'):
        generate(basis, source_dir, output_dir)
