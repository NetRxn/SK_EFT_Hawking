"""Emit the raw parser and original weight-five replay for the two pinned #833 inputs.

    uv run python -m scripts.research.spatial_replay INPUTS x > /tmp/ReadoutX.lean

Use z for the other input. These are Lean source files, with proof obligations checked
by the kernel. The printer is specific to the repeat structure and terminal readout
of these exact schedules. It emits the source including its final newline. Its typed
instructions are proposals that must be justified by the repository's parser.
"""

import argparse
from functools import reduce
from json import dumps
from operator import xor
from pathlib import Path

from scripts.research.spatial_source import schedule

TARGETS = {"x": ([15, 18, 21, 24, 27], 224), "z": ([1, 6, 7, 21, 27], 210)}
ONE = {"X_ERROR": ".xError", "Z_ERROR": ".zError", "DEPOLARIZE1": ".depolarizeOne"}
PAIR = {"CX": ".cx", "DEPOLARIZE2": ".depolarizeTwo"}

# Use the same fold as parseStimSubset, carrying line numbers and the live stack.
HEADER = r"""import SKEFTHawking.FaultTolerance.CircuitFaultStimSubset
import Batteries.Tactic.OpenPrivate
import Init.Data.List.SplitOn.Lemmas

namespace SKEFTHawking.FaultTolerance.CircuitFaultDistance.RawSegments

open private BlockStack BlockStack.mk Block.mk addLine countRecords from SKEFTHawking.FaultTolerance.CircuitFaultStimSubset

abbrev Located := List (Nat × ExpandedInstruction)

private def base (done : Located) : BlockStack := BlockStack.mk (Block.mk 0 1 done) []

private def inside (done body : Located) : BlockStack :=
  BlockStack.mk (Block.mk 3 5 body) [Block.mk 0 1 done]

private def scan (start : Nat) (s : BlockStack) (ls : List (List Char)) :=
  (ls.zipIdx start).foldlM (fun input (line, number) ↦ addLine input line number) s

private def Valid (start : Nat) (s : BlockStack) (ls : List (List Char)) (out : BlockStack) : Prop :=
  (∀ line ∈ ls, '\n' ∉ line) ∧ scan start s ls = .ok out

private theorem combine {i j : Nat} {s t u : BlockStack} {as bs : List (List Char)}
    (left : Valid i s as t) (right : Valid j t bs u) (offset : i + as.length = j) :
    Valid i s (as ++ bs) u := by
  obtain ⟨ha, h⟩ := left
  obtain ⟨hb, k⟩ := right
  refine ⟨fun l hl ↦ (List.mem_append.mp hl).elim (ha l) (hb l), ?_⟩
  unfold scan at h k ⊢
  rw [List.zipIdx_append, List.foldlM_append, offset, h]
  exact k

private def Checked (rev : Located) (m n : Nat) : Prop :=
  (rev.reverse.foldlM countRecords m).toOption = some n

private theorem checked_ok {rev : Located} {m n : Nat} (h : Checked rev m n) :
    rev.reverse.foldlM countRecords m = .ok n := by
  unfold Checked at h
  cases he : rev.reverse.foldlM countRecords m with
  | error _ => rw [he] at h; contradiction
  | ok k =>
    rw [he] at h
    exact congrArg Except.ok (Option.some.inj (show some k = some n from h))

private theorem checked_add {a b : Located} {i j k : Nat}
    (ha : Checked a i j) (hb : Checked b j k) : Checked (b ++ a) i k := by
  unfold Checked
  rw [List.reverse_append, List.foldlM_append, checked_ok ha]
  exact hb

private theorem checked_repeat {f : Nat → Nat} {body : Located} {n : Nat}
    (h : ∀ i ∈ List.range n, Checked body (f i) (f (i + 1))) :
    Checked (List.replicate n body).flatten (f 0) (f n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons]
    exact checked_add (ih fun i hi ↦ h i (List.mem_range.mpr
      (Nat.lt_succ_of_lt (List.mem_range.mp hi)))) (h n (by simp))

private theorem parsed {ls : List (List Char)} {rev : Located} {n : Nat}
    (checked : Valid 1 (base []) ls (base rev)) (nonempty : ls ≠ [])
    (bounds : Checked rev 0 n) :
    parseStimSubset (String.ofList (['\n'].intercalate ls)) = .ok (rev.reverse.map Prod.snd) := by
  obtain ⟨clean, ok⟩ := checked
  unfold parseStimSubset
  rw [String.toList_ofList, List.splitOn_intercalate _ clean nonempty]
  change (scan 1 (base []) ls >>= _) = _
  rw [ok]
  change (rev.reverse.foldlM countRecords 0 >>= _) = _
  rw [checked_ok bounds]
  rfl
"""


def translate(instruction):
    """Use the ordered targets, including both members of every paired location."""
    op, arg, targets = instruction
    ts = list(targets)
    if op in ("R", "RX"):
        return f".reset .{'x' if op == 'RX' else 'z'} {ts}"
    if op in ("M", "MX"):
        return f".measure .{'x' if op == 'MX' else 'z'} {str(bool(arg)).lower()} {ts}"
    if op in PAIR:
        pairs = ", ".join(
            f"pair{u}_{v}" for u, v in zip(ts[::2], ts[1::2], strict=True)
        )
        return f"{PAIR[op]} [{pairs}]"
    if op in ONE:
        return f"{ONE[op]} {ts}"
    if op == "DETECTOR":
        return f".detector {ts}"
    if op == "OBSERVABLE_INCLUDE":
        return f".observableInclude {int(arg)} {ts}"
    if op == "TICK":
        return ".tick"
    raise ValueError(op)


def raw_proof(raw, b):
    """Keep each repeat marker separate and combine contiguous parses in a balanced tree."""
    full = schedule(raw, b)
    source_lines = raw.decode("ascii").split("\n")
    if (
        len(source_lines) != 835
        or source_lines[-1]
        or source_lines[2] != "REPEAT 5 {"
        or source_lines[71] != "}"
    ):
        raise ValueError("unexpected repeat layout")
    # Source line 4 starts the body. Line 73 follows all five copies.
    located = dict(
        zip([1, 2, *range(4, 72), *range(73, 835)], full[:70] + full[342:], strict=True)
    )
    suffix = b.upper() + "Full"
    lines = [
        HEADER.replace(
            "CircuitFaultDistance.RawSegments",
            "CircuitFaultDistance.RawSegments." + suffix,
        )
    ]
    pairs = sorted(
        {
            (u, v)
            for g, _, ts in full
            if g in PAIR
            for u, v in zip(ts[::2], ts[1::2], strict=True)
        }
    )
    for u, v in pairs:
        lines.append(f"private def pair{u}_{v} : QubitPair := ⟨{u}, {v}, by decide⟩")
    # Bound each kernel parse by both the number of lines and total characters.
    bounds = []
    at = 0
    while at < len(source_lines):
        end = at + 1
        while (
            end < len(source_lines)
            and end - at < 12
            and sum(len(line) for line in source_lines[at : end + 1]) < 500
            and end not in (2, 3, 71, 72)
        ):
            end += 1
        bounds.append((at, end))
        at = end
    rev = "[]"
    prefix = None
    current = "(base [])"
    image = []
    expanded = []
    rebuilt = []
    num = 0
    oldproof = None
    # Each proof transports the current stack to the next. Record proofs
    # cover the expanded prefix only after we close the repeat.
    for i, (start, end) in enumerate(bounds):
        part = source_lines[start:end]
        assert all("\n" not in line for line in part)
        encoded = dumps(part)
        rebuilt += part
        lines.append(
            f"private def raw{i} := ({encoded} : List String).map String.toList"
        )
        name = f"rev{i}"
        if part == ["REPEAT 5 {"]:
            prefix = rev
            inside = []
            rev = "[]"
        elif part == ["}"]:
            assert prefix is not None
            lines.append(
                f"private def {name} : Located := (List.replicate 5 {rev}).flatten ++ {prefix}"
            )
            change = sum(len(t) for g, _, t in inside if g in ("M", "MX"))
            final = num + 5 * change
            lines.append(
                f"private theorem cnt{i} : Checked {name} 0 {final} := by\n  exact checked_add {oldproof} (checked_repeat (n := 5) (body := {rev}) (f := fun j ↦ {num} + j * {change}) (by unfold Checked; decide +kernel))"
            )
            num = final
            oldproof = f"cnt{i}"
            rev = name
            prefix = None
            expanded += inside * 5
        else:
            data = []
            for j, _ in enumerate(part, start + 1):
                if j in located:
                    ins = located[j]
                    data.append(f"({j}, {translate(ins)})")
                    (inside if prefix is not None else expanded).append(ins)
            literal = "[" + ", ".join(reversed(data)) + "]"
            lines.append(f"private def {name} : Located := {literal} ++ {rev}")
            if prefix is None:
                final = sum(len(t) for g, _, t in expanded if g in ("M", "MX"))
                lines.append(f"private theorem cnt{i} : Checked {name} 0 {final} := by")
                if oldproof:
                    lines.append(
                        f"  exact checked_add {oldproof} (b := {literal}) (k := {final}) (by unfold Checked; decide +kernel)"
                    )
                else:
                    lines.append("  unfold Checked; decide +kernel")
                num = final
                oldproof = f"cnt{i}"
            rev = name
        nxt = f"(inside {prefix} {rev})" if prefix is not None else f"(base {rev})"
        lines.append(
            f"private theorem pass{i} : Valid {start + 1} {current} raw{i} {nxt} := by\n  exact ⟨by decide +kernel, by rfl⟩"
        )
        current = nxt
        image.append((start + 1, f"raw{i}", f"pass{i}"))
    assert full == expanded and rebuilt == source_lines
    assert "\n".join(rebuilt).encode() == raw

    # Build a balanced tree of composition proofs, preserving all line offsets.
    def glue(rows):
        if len(rows) == 1:
            return rows[0]
        k = len(rows) // 2
        a, chunk, h = glue(rows[:k])
        _, rem, p = glue(rows[k:])
        return (a, f"({chunk} ++ {rem})", f"(combine {h} {p} (by decide +kernel))")

    _, text, proof = glue(image)
    count = sum(len(t) for g, _, t in full if g in ("M", "MX"))
    lines.append(f"def sourceLines := {text}")
    lines.append("def sourceText := String.ofList (['\\n'].intercalate sourceLines)")
    lines.append(
        f"def program : List ExpandedInstruction := {rev}.reverse.map Prod.snd"
    )
    lines.append(
        f"theorem raw_parse : parseStimSubset sourceText = .ok program := by\n  exact parsed (n := {count}) {proof} (by decide +kernel) {oldproof}"
    )
    lines.append("#print axioms raw_parse")
    lines.append(
        "end SKEFTHawking.FaultTolerance.CircuitFaultDistance.RawSegments." + suffix
    )
    return "\n".join(lines) + "\n"


def upper_proof(raw, b):
    """Check the five expected unprojected forward signatures and their replay."""
    qs, mask = TARGETS[b]
    ops = schedule(raw, b)
    measure = "MX" if b == "x" else "M"
    if len(ops) != 1104 or ops[343] != (measure, "0.001", tuple(range(30))):
        raise ValueError("unexpected final noisy measurement")
    # The final readout appends the targets in order, so target q has lookback 30-q.
    sig = []
    for q in qs:
        d = o = idx = 0
        for g, a, t in ops[344:]:
            if g not in ("DETECTOR", "OBSERVABLE_INCLUDE"):
                raise ValueError("unexpected output instruction")
            if t.count(30 - q) % 2:
                if g == "DETECTOR":
                    d ^= 1 << idx
                else:
                    o ^= 1 << int(a)
            if g == "DETECTOR":
                idx += 1
        if idx != 750 or d % 2**735:
            raise ValueError("unexpected terminal detector mask")
        sig.append((d, o))
    if reduce(xor, (d for d, _ in sig)) or reduce(xor, (o for _, o in sig)) != mask:
        raise ValueError("incorrect readout parity")
    B = b.upper()
    ns = f"SKEFTHawking.FaultTolerance.CircuitFaultDistance.RawSegments.{B}Full"
    definitions = "\n".join(
        f"private def p{i} : SourceOccurrence × Signature := (Spatial.Readout.fault .{b} {q}, ⟨0x{d >> 735:x} <<< 735, {o}⟩)"
        for i, (q, (d, o)) in enumerate(zip(qs, sig, strict=True))
    )
    facts = "\n".join(
        f"private theorem h{i} : forwardSignature program p{i}.1 = some p{i}.2 := by decide +kernel"
        for i in range(5)
    )
    return f"""namespace {ns}

{definitions}

{facts}

private def targets := [p0, p1, p2, p3, p4]
def witness : List Event := targets.map fun p ↦ ⟨p.1.source, p.2⟩
def actual : Contract := sourceContract program fun f ↦ (forwardSignature program f).getD ⟨0, 0⟩

theorem parity_checked : parity witness = ⟨0, {mask}⟩ := by decide +kernel

theorem upper : replay actual witness = true := by
  have response : ∀ p ∈ targets, forwardSignature program p.1 = some p.2 := by
    intro p hp
    simp only [targets, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  refine decide_eq_true ⟨⟨?_, by decide +kernel⟩, ?_⟩
  · intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    have hr := response p hp
    have hm : matchesSourceOccurrence program p.1 = true := by
      by_contra h
      simp [forwardSignature, runSingleFault, h] at hr
    exact mem_sourceContract_iff.mpr ⟨p.1, matchesSourceOccurrence_iff.mp hm, by
      simp only [hr, Option.getD_some]⟩
  · rw [parity_checked]
    decide +kernel
#print axioms upper
end {ns}
"""


def emit(raw, b):
    return (
        "import SKEFTHawking.FaultTolerance.CircuitFaultSpatialReadout\n"
        + raw_proof(raw, b)
        + upper_proof(raw, b)
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("basis", choices=tuple(TARGETS))
    args = parser.parse_args()
    raw = (args.directory / f"qec_30_10_5_{args.basis}.stim").read_bytes()
    print(emit(raw, args.basis), end="")


if __name__ == "__main__":
    main()
