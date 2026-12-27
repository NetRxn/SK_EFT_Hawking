# RHMC vestigial campaign — runbook

How to run the HS+RHMC lattice program, and what its results can decide. Engine internals and the
resource profile live in the companion [`RHMC_MLX_RUNBOOK.md`](RHMC_MLX_RUNBOOK.md); this document
is the *what-to-run*.

## What this model can decide

Read this before you start a run. The statements are proved in
`lean/SKEFTHawking/VestigialLatticeWeight.lean` and explained in issue #474.

- **The averaged tetrad is not an order parameter.** A local sign symmetry makes its mean zero at
  every coupling, mass and volume. `tet_m2 = |⟨h⟩_vol|²` sits at its floor `16⟨h²⟩/V` by an exact
  identity. A run that reproduces the floor tests the code and not the physics.
- **The off-diagonal metric is not an order parameter** for the same reason.
- **The coupling is not a free parameter.** Binder ratios depend on `m/√g` and `L` alone. At
  `m = 0` a scan in `g` stays in one state, so do not scan `g` at `m → 0`. Choose values of `m/√g`.
- **Two quantities can show order:** the diagonal part of the traceless metric, with the reference
  value `24⟨h²⟩²/V` for independent links, and the traceless part of `h^a h^b` on one link, with the
  reference value `72⟨h²⟩²/V`. Their ratios to these values stay constant with volume without order
  and grow like `V` with order.
- **The total `Tr Q²` mixes both kinds.** Two thirds of its reference value come from the
  off-diagonal part, so use the diagonal part alone.

The stored runs at L=8, m=0.05 show no sign of order in either quantity. Larger volumes of the same
model at small `m/√g` are low priority. A scan for a transition needs an action with a second scale,
such as a hopping term without `h`.

## Method

**Engine — Hasenbusch(K=1), refined solver, chronological inversion off.** The sampler splits the
fermion determinant `det(M+m²)^½ = det(M+μ²)^½ · det[(M+m²)/(M+μ²)]^½` with the balanced split
`μ² = √(m²·λmax)`, so each factor carries condition number ≈ √(λmax/m²) (~1300 at the reference
point) instead of the full κ ≈ 1.7×10⁶. This mass preconditioning is what makes the campaign
trustworthy: it is exact (the FP64 Metropolis test gives `⟨e^-ΔH⟩ = 1`) and it decorrelates the
order parameter roughly five times faster than the single-pseudofermion sampler — the integrated
autocorrelation time is `τ(tet) ≈ 6–8` versus `≈ 34`. The diagonal metric has much
longer correlation times than the tetrad, so check its own τ before you quote an error.

Chronological inversion (warm-starting the MD force solves) is **off**. It buys a small speedup at
mild masses but softens reversibility enough to bias `⟨e^-ΔH⟩` to ~0.92 in the stiff (small-mass,
high-κ) regime, and it is not validated with the Hasenbusch trajectory. `--hasenbusch` selects the
mass-preconditioned engine with chrono off and its tuned working point automatically; there are no
extra flags to set for the reference mass.

**Certification gate.** Every coupling must hold `⟨e^-ΔH⟩ ≈ 1` (`rhmc_monitor` flags `RED_BIAS`
otherwise). This is the correctness guarantee — a biased point cannot be rescued by more statistics,
so a `RED_BIAS` means stop and diagnose, not run longer.

**Thermalization is cut once.** The driver discards its `--n-therm` trajectories and saves
measurement-only history (recording `n_therm_done` in each npz). The analysis reads that marker and
does not re-cut, so you set thermalization on the driver and analyze with no `--therm` flag. Confirm
equilibration after the fact with `⟨h²⟩/(2g)`. It is exactly 1.25 at `m = 0` and slightly less at small
`m/√g`, and it approaches this value from below. At L=8 and g=8 this took about 300 trajectories in
total. The slowest modes of the diagonal metric have correlation times up to about 70 trajectories, so
take errors from the spread of the replicas.

**One engine per extrapolation.** Fits in the volume or in `m/√g` must use data from this engine.
Historical Rust/torch nulls corroborate but are not part of the primary dataset — regenerate rather
than mix.

## How to run

Runs launch from the `mlx-hikappa` worktree (which carries the validated engine) and write to the
main checkout's gitignored `data/`. A run is a single GPU-bound process; do not launch parallel
driver processes (they serialize and contend for the one GPU). Use `caffeinate -is` on AC with the
lid open so macOS sleep cannot stall it.

```bash
cd /Users/johnroehm/Programming/PythonEnvironments/Physics/Fluid-Based-Physics-Research/SK_EFT_Hawking/.claude/worktrees/mlx-hikappa
OUT=/Users/johnroehm/Programming/PythonEnvironments/Physics/Fluid-Based-Physics-Research/SK_EFT_Hawking/data/rhmc/L8mlx_m0.05_hasenbusch
caffeinate -is env PYTHONUNBUFFERED=1 uv run --no-sync python scripts/run_rhmc_gpu_production.py \
  --backend mlx --hasenbusch \
  --mass 0.05 --l 8 --replicas 16 \
  --couplings-only 3 4 5 6 8 \
  --n-therm 150 --n-meas 400 \
  --outdir "$OUT" >> "$OUT/run.log" 2>&1 &
```

`--hasenbusch` selects the engine, chrono-off, and the tuned working point (n_md=16, eps=0.031,
hb-n-inner=4) in one flag. `uv run --no-sync` uses the worktree venv as-is (a bare
`uv sync --extra mlx` would drop torch). Every run is checkpoint-resumable: re-running the identical
command reloads each coupling's npz, skips finished couplings, continues a partially-thermalized
chain, and preserves acceptance counters — so it can be started and stopped freely in whatever
chunks the machine's availability allows.

Watch progress with `scripts/rhmc_monitor.py "$OUT"` (add `--watch 300` to poll): expect
`⟨e^-ΔH⟩ ≈ 1.00`, acc ≈ 0.95–0.97, `τ ≈ 6–10`, and per-coupling `RED_NULL` / `GREEN` / `YELLOW`.

## Working points

At fixed trajectory length `τ_traj = eps·n_md ≈ 0.5`, measured at the worst-case coupling g=8
(milder couplings are safer). The fermion force stiffens as m→0, so eps shrinks with mass; never
reuse a lighter-mass step size at a stiffer one. The m=0.05 row is the built-in `--hasenbusch`
default (`resolve_working_point`) — you pass it only to override. For a new (L, m) corner, confirm
acc ≳ 0.90 and `⟨e^-ΔH⟩ ≈ 1` with a short scan first (`scan_rhmc_l8_stepsize.py`).

| mass | `--n-md` | `--eps` | `--hb-n-inner` | acc (g=8) | note |
|---|---|---|---|---|---|
| **0.05** | **16** | **0.031** | **4** | **0.97** | default; measured |
| 0.1 | ~16–20 | ~0.035 | 4 | — | scan before use (less stiff → tolerates ≥ m=0.05 eps) |
| 0.2 | ~16–20 | ~0.04 | 4 | — | scan before use |

`μ²` defaults to the balanced `√(m²·λmax)` per coupling; `--n-poles 24` is a floor that auto-bumps
to hold the heatbath fit (unsigned relerr ≤ 1e-3). Leave both alone.

## Statistics

The driver averages the 16 replicas per trajectory before the autocorrelation analysis, so the
displayed effective sample count is `neff = n_meas / (2τ)` — the replicas sharpen the error bar but
do not raise the displayed neff; τ gates it. At `τ ≈ 7`, `n_meas = 400` gives `neff ≈ 28`, well past
the threshold where the monitor trusts the τ estimate and the noise-floor comparison. This is why
the engine's τ reduction, not raw per-trajectory speed, is the thing that makes the null credible.

## The sequence

Each phase writes to `data/rhmc/L{L}mlx_m{mass}` (or an explicit `--outdir`) and ends in an analysis
gate that decides whether to proceed, expand, or ship.

**Step 1 — reference point: L=8, m=0.05, g = 3, 4, 5, 6, 8. Done.** These are five nearby values of
`m/√g` between 0.018 and 0.029. The diagonal metric and the products on one link are at their
reference values for independent links.

**Step 2 — volume at one value of `m/√g`.** Compare the two invariant order parameters at two or
more volumes. *Gate:* a ratio to the reference value that grows with volume is a candidate for order;
a constant ratio is not. A Binder ratio of the averaged tetrad decides nothing.

**Step 3 — larger `m/√g`.** Only values of `m/√g` well outside the range of Step 1 give new
information about this model. Scan `m/√g` at fixed `g`, so that the step size stays valid.

**Step 4 — an action with a second scale.** This is where a transition can be looked for. It needs
new code and its own checks of the symmetry before any run.

## Open areas for re-evaluation

- **Larger volumes and the 3090.** Cost grows ∝ L⁴; L=12 is a multi-day run. The fused Metal hop
  kernel is Metal-only, so on CUDA the engine falls back to the slower einsum path — the 3090's
  per-trajectory advantage is not realized until a CUDA kernel exists, and the CUDA path must be
  parity-checked (`validate_cuda_rhmc.py`) before its results are trusted, since Metal is FP32-only
  and the refined solver's precision seam behaves differently on native-FP64 hardware.
- **Solver envelope.** Deflation of the heatbath's low-mode tail is not implemented, so the current
  practical envelope is L ≤ 12, m ≥ 0.05. L=16 or smaller masses need solver work first.
- **Critical slowing at a transition.** If the FSS gate fires, τ spikes where the physics is;
  Hasenbusch helps but may not fully cure it — budget extra statistics there.
- **Per-corner working points.** Each new (L, m) needs its own short acc / `⟨e^-ΔH⟩` scan; the
  lighter-mass entries in the working-point table are estimates pending measurement.
- **τ-reduction rigor.** The ~5× autocorrelation reduction is measured against the single-PF
  engine's estimator on a separate run. A matched single-PF chrono-off arm from the same
  configuration (~2.7 h, identical estimator) would turn it into a referee-proof number. Not
  required to run the campaign; worth it for the methods write-up.
- **κ-gate merge.** The safe chrono default for the *single-PF* engine lives on the
  `mlx-rhmc-hikappa-chrono` branch. Until it merges, a single-PF run from `main` at m ≤ 0.05 needs
  an explicit `--no-chrono`. The Hasenbusch path used by this campaign is unaffected.

## Change history

- **2026-07-16.** Diagnosed the g=8 `RED_BIAS` from the first L=8 m=0.05 scan: chronological
  inversion softens reversibility and biases `⟨e^-ΔH⟩` (≈0.92) in the stiff regime; a confirmation
  chain (chrono-off `⟨e^-ΔH⟩ → 0.997` vs chrono-on plateau 0.92, identical RNG) settled it, ruling
  out both a finite-sample estimator artifact and the heatbath approximation.
- **2026-07-16.** Adopted Hasenbusch as the campaign engine: confirmed exact at the stiff point
  (`⟨e^-ΔH⟩ = 1.0000` over 140×16) with `τ(tet) ≈ 6–8` vs ≈ 34, and tuned its working point to
  (16, 0.031) at 73 s/traj.
- **2026-07-17.** Made the engine correct-by-default (commit `ff503aba`): `--hasenbusch` selects
  chrono-off and the tuned working point; `analyze_rhmc_vestigial.py` auto-detects driver-thermalized
  data and no longer double-cuts. Earlier state required these to be passed by hand.
