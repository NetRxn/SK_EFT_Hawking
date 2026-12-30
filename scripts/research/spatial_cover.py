"""Generate the concrete projected-distance certificate for a pinned #833 input.

    uv run python -m scripts.research.spatial_cover INPUTS x > /tmp/ExactX.lean

Choose x or z. The generated source imports the reusable pullback library.
The output must elaborate and pass the printed axiom checks. The host-side
cross-checks and the presence of a theorem statement do not prove the result.

The four parts share one schedule and one pool. The parser yields a typed
program and an upper replay. A triangular pair proof covers every signed row.
A 68-instruction body returns to the incoming frame weights. Every detector
and observable then contributes to the record vector, whose equality with
the repeated body vector closes the final cut. The last proof binds this
construction to the exact parsed instruction list.
"""

import argparse
from pathlib import Path

from scripts.research.spatial_fold import (
    PINS,
    inventory,
    lean,
    pages,
    pair_labels,
    projection,
    template,
)
from scripts.research.spatial_matching import layout
from scripts.research.spatial_replay import emit, translate
from scripts.research.spatial_source import record_columns, schedule


def show(v):
    """Split a combined signed column into a Lean signature."""
    return f"⟨{v >> 10:#x}, {v & 1023}⟩"


def lit(xs):
    return "[" + ", ".join(map(str, xs)) + "]"


def path(raw, b):
    """Emit the reverse-time calculation and its forward, ordered path proof."""
    ops = schedule(raw, b)
    ns = (
        "SKEFTHawking.FaultTolerance.CircuitFaultDistance.RawSegments."
        + b.upper()
        + "Full"
    )
    lines = [
        f"namespace {ns}",
        "open Spatial.Fold Spatial.Fold.Pull Spatial.Fold.Replay" + b.upper(),
    ]
    wr = lines.append

    def proj(v):
        return projection(b, v >> 10) << 10 | (v & 1023)

    _, cycle, data = template(b, ops, list(map(proj, record_columns(ops))))
    # The first element of a history is always the newest measurement.
    wr("def cycle : List Signature := " + lit(map(show, reversed(cycle))))
    wr(
        "def finalData : Reads := "
        + lit(f"({q},{show(v)})" for q, v in enumerate(data))
    )
    wr(f"def dataCut := beforeRead .{b} emptyWeights finalData")
    wr("def bodyOps : List ExpandedInstruction := " + lit(map(translate, ops[2:70])))
    # Each step goes from the calculated input cut to the previously known output cut.
    names = {70: "dataCut"}
    records = {70: "cycle ++ old"}
    hist = len(cycle)
    # For a measurement the incoming record prefix is shorter by the target count.
    for i in reversed(range(2, 70)):
        g, arg, ts = ops[i]
        term = translate(ops[i])
        wr(f"def op{i} : ExpandedInstruction := {term}")
        after = names[i + 1]
        names[i] = after
        records[i] = records[i + 1]
        if g == "CX":
            qs = term[len(".cx ") :]
            wr(f"def pairs{i} : List QubitPair := {qs}")
            wr(f"def w{i} := pairs{i}.foldr (fun p t ↦ Weights.cx t p) {after}")
            names[i] = f"w{i}"
            tr = f"cx_step (w := {after}) pairs{i}"
        elif g in ("R", "RX"):
            wr(f"def reset{i} : List Nat := {lit(ts)}")
            wr(f"def w{i} := reset{i}.foldr (fun q t ↦ Weights.clear t q) {after}")
            names[i] = f"w{i}"
            tr = f"reset_step (w := {after}) .{'x' if g == 'RX' else 'z'} reset{i}"
        elif g in ("M", "MX"):
            if not arg or hist < len(ts):
                raise ValueError("unexpected measurement")
            vals = cycle[hist - len(ts) : hist]
            hist -= len(ts)
            bas = ".x" if g == "MX" else ".z"
            wr(
                f"def ps{i} : Reads := "
                + lit(f"({q},{show(v)})" for q, v in zip(ts, vals, strict=True))
            )
            wr(f"def w{i} := beforeRead {bas} {after} ps{i}")
            names[i] = f"w{i}"
            if hist:
                wr(
                    f"def hist{i} : List Signature := "
                    + lit(map(show, reversed(cycle[:hist])))
                )
                records[i] = f"hist{i} ++ old"
            else:
                records[i] = "old"
            tr = f"measure_step (w := {after}) (rs := {records[i]}) {bas} ps{i} neutral (by decide +kernel)"
        elif g == "TICK":
            tr = "tick_step"
        else:
            if g not in ("DEPOLARIZE1", "DEPOLARIZE2", "X_ERROR", "Z_ERROR"):
                raise ValueError("unexpected gate")
            tr = f"noise_step (ins := op{i}) (w := {after}) (by trivial) (by decide +kernel)"
        wr(
            f"theorem t{i} (old : List Signature) : Step pool0 (timed {names[i]} ({records[i]})) (timed {after} ({records[i + 1]})) op{i} :=\n  {tr}"
        )
    if hist:
        raise ValueError("unconsumed history")
    # Force only this equality after all noise and measurement steps have checked.
    wr("deriving instance DecidableEq for Weights")
    wr(f"theorem fixed : {names[2]} = dataCut := by decide +kernel")
    wr(
        "theorem one (old : List Signature) : Path pool0 (timed dataCut old) bodyOps (timed dataCut (cycle ++ old)) := by"
    )
    wr(
        "  have h : Path pool0 (timed "
        + names[2]
        + " old) bodyOps (timed dataCut (cycle ++ old)) :="
    )
    wr(
        "    "
        + "".join(f".cons (t{i} old) (" for i in range(2, 70))
        + ".nil _"
        + ")" * 68
    )
    wr("  rw [fixed] at h")
    wr("  exact h")
    wr("#print axioms one")
    # A proof for all original lookbacks using the very same record coefficients.
    slots = layout()
    edges = []
    j = 0
    for k, (g, a, ts) in enumerate(ops[344:]):
        if not all(1 <= t <= 930 for t in ts):
            raise ValueError("lookback outside history")
        col = proj(1 << (slots[j] + 10)) if g == "DETECTOR" else 1 << int(a)
        end = j + int(g == "DETECTOR")
        edges.append((j, end, k, col, g, a, ts))
        j = end
    if j != 750 or len(edges) != 760:
        raise ValueError("wrong output count")
    wr("def rs760 : List Signature := []")
    # Repeat references cancel by XOR. The proof still checks every lookback.
    check = [0] * 930
    for start, end, k, col, g, arg, ts in reversed(edges):
        for t in ts:
            check[t - 1] ^= col
        wr(f"def ds{k} : List Nat := {lit(ts)}")
        wr(f"def rs{k} := scatter {show(col)} ds{k} rs{k + 1}")
        ins = (
            f".detector ds{k}" if g == "DETECTOR" else f".observableInclude {arg} ds{k}"
        )
        method = "detector_step" if g == "DETECTOR" else "observable_step " + arg
        wr(f"def out{k} : ExpandedInstruction := {ins}")
        wr(
            f"theorem st{k} : Step pool0 (output .{b} 930 {start} rs{k}) (output .{b} 930 {end} rs{k + 1}) out{k} :=\n  {method} (is := ds{k}) (v := {show(col)}) (by decide +kernel) (by decide +kernel)"
        )
    if check != list(reversed(cycle * 5 + data)):
        raise ValueError("record reconstruction mismatch")
    for first in range(0, 760, 10):
        stop = first + 10
        wr(
            f"def outs{first} : List ExpandedInstruction := "
            + lit(f"out{k}" for k in range(first, stop))
        )
        a = edges[first][0]
        z = edges[stop - 1][1]
        wr(
            f"theorem suffix{first} : Path pool0 (output .{b} 930 {a} rs{first}) outs{first} (output .{b} 930 {z} rs{stop}) :=\n  "
            + "".join(f".cons st{k} (" for k in range(first, stop))
            + ".nil _"
            + ")" * 10
        )

    def combine_blocks(i, j):
        if j - i == 1:
            return f"outs{i * 10}", f"suffix{i * 10}"
        m = (i + j) // 2
        a, x = combine_blocks(i, m)
        c, y = combine_blocks(m, j)
        return f"({a} ++ {c})", f"(Path.append {x} {y})"

    chunks, chk = combine_blocks(0, 76)
    wr("def suffixOps := " + chunks)
    wr(
        f"theorem suffix : Path pool0 (output .{b} 930 0 rs0) suffixOps (output .{b} 930 750 []) :=\n  "
        + chk
    )
    wr("def history := (List.replicate 5 cycle).flatten")
    wr("def expected := (finalData.map Prod.snd).reverse ++ history")
    wr("theorem actual_records : rs0 = expected := by decide +kernel")
    wr("theorem count_records : expected.length = 930 := by decide +kernel")
    wr(
        f"theorem terminal : Path pool0 (output .{b} expected.length 0 expected) suffixOps (output .{b} 930 750 []) := by\n  rw [count_records, ← actual_records]\n  exact suffix"
    )
    wr("def startQ : List Nat := " + lit(range(30)))
    wr(f"def startIns : ExpandedInstruction := {translate(ops[1])}")
    wr(f"def startOps : List ExpandedInstruction := [.reset .{b} startQ, startIns]")
    wr("def initW := startQ.foldr (fun q w ↦ Weights.clear w q) dataCut")
    wr(
        "theorem start_path : Path pool0 (timed initW []) startOps (timed dataCut []) :=\n"
        f"  .cons (reset_step (w := dataCut) .{b} startQ) (.cons\n"
        "    (noise_step (ins := startIns) (w := dataCut) (by trivial) (by decide +kernel)) (.nil _))"
    )
    wr(
        f"def terminalOps : List ExpandedInstruction := [.tick, .measure .{b} true startQ]"
    )
    wr(
        f"theorem last_path : Path pool0 (timed dataCut history) terminalOps (output .{b} expected.length 0 expected) :=\n"
        "  .cons tick_step (.cons (last_step\n"
        f"    (measure_step (w := emptyWeights) (rs := history) .{b} finalData neutral (by decide +kernel)) .{b}) (.nil _))"
    )
    wr(
        "def constructed := (startOps ++ (List.replicate 5 bodyOps).flatten) ++ (terminalOps ++ suffixOps)"
    )
    wr("deriving instance DecidableEq for ExpandedInstruction")
    wr("theorem constructed_eq : constructed = program := by decide +kernel")
    wr(
        f"theorem cover : Covers .{b} program pool0 := by\n"
        "  rw [← constructed_eq]\n"
        "  have rounds := fixed_body dataCut bodyOps cycle one 5 []\n"
        "  rw [List.append_nil] at rounds\n"
        "  have h := (start_path.append rounds).append (last_path.append terminal)\n"
        "  exact covers_of_path h ⟨rfl, rfl, rfl⟩ (start_value initW)\n"
        f"    (fun s _ ↦ output_value .{b} 930 750 s)"
    )
    wr("#print axioms cover")
    wr(
        "theorem exact_five : parseStimSubset sourceText = .ok program ∧ ExactDistance actual 5 := by"
    )
    wr("  exact ⟨raw_parse, Spatial.Fold.source_distance_five neutral ok0 cover")
    wr("    (w := witness) (by decide +kernel) upper⟩")
    wr("#print axioms exact_five")
    wr("end " + ns)
    return "\n".join(lines) + "\n"


def certificate(raw, b):
    """Print all proofs together so that the final theorem checks all links."""
    rows = inventory(raw, b)
    _, expected, n, _ = PINS[b]
    labels = pair_labels(rows)
    if len(labels) != expected:
        raise ValueError("wrong projected key count")
    block = lean(b, rows, pages(labels, n), n, 8)
    if next(block) != "import SKEFTHawking.FaultTolerance.CircuitFaultSpatialFold":
        raise ValueError("unexpected import")
    parser = emit(raw, b)
    cut = parser.index("namespace ")
    return (
        parser[:cut]
        + "import SKEFTHawking.FaultTolerance.CircuitFaultSpatialPull\n\n"
        + "\n".join(block)
        + "\n"
        + parser[cut:]
        + path(raw, b)
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("basis", choices=("x", "z"))
    args = parser.parse_args()
    raw = (args.directory / f"qec_30_10_5_{args.basis}.stim").read_bytes()
    print(certificate(raw, args.basis), end="")


if __name__ == "__main__":
    main()
