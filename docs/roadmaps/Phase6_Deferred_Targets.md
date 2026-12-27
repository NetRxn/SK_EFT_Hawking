# Phase 6+ Deferred Targets

**Purpose:** Track high-value formalization targets beyond the current phase. Deep research timelines assume human effort; our pipeline + Aristotle has consistently compressed months→days.

**Created:** April 4, 2026
**Updated:** May 31, 2026: **9,944 theorems (9,919 substantive + 25 placeholder), 751 modules, 0 sorry, 0 axioms** (ground truth: `docs/counts.json`, generated 2026-05-30).

> **Header note (2026-05-31 refresh):** This register had not been refreshed since 2026-04-06, when the project stood at 2,232 theorems / 94 modules / 33 sorry / 1 axiom. The intervening Phases 5q–6z closed essentially every deferred target that had a near-term discharge path — most importantly the **verified-quantum-compilation arc** and the bordism/topology finalizations. The project is now **zero sorry, zero axioms**. The genuine remaining future-work list is much shorter and lives in the new **"Current deferred / future-work register (2026-05-31)"** section below; the historical sections that follow it are preserved for provenance but their per-item counts and "Aristotle in flight" statuses are stale and superseded by the current register.

---

## Current deferred / future-work register (2026-05-31)

These are the project's **genuine** open future-work items as of 2026-05-31, replacing the stale Tier-1/Tier-2 lists below (which are kept for provenance only). All near-term-dischargeable Phase 5/6 targets are now CLOSED (see "Completed since last update").

### Mathlib upstreaming (lead PRs — Mathlib lacks these)
1. **Concrete-radius matrix logarithm** `matrixMercatorLog` — a Banach-algebra logarithm with a *named* convergence radius; Mathlib has no such log. Lead PR of the upstream batch. (Project modules: `GenericSUdMatrixMercatorLog`, `MatrixExpLocalHomeomorphMathlibPR`.)
2. **Generic order-2 BCH cubic** — the matrix Baker–Campbell–Hausdorff cubic remainder (`MatrixBCHCubicMathlibPR`).
3. **SU(d) Cartan density-from-witness** (`CartanFinalStepSUdGenericMathlibPR`) and **matrix-exp local homeomorphism** (`MatrixExpLocalHomeomorphMathlibPR`).
4. **lean-tensor-categories extraction** — the older 114-theorem categorical-infrastructure upstream (gated on Mathlib relationship-building; see the Phase 5o Wave 5 entry retained in the addendum below).

### Quantum-compilation refinements (substrate complete; these are extensions)
5. **Ross–Selinger optimal `ℤ[ω][1/√2]` synthesis** — the length-*optimal runnable* compiler, vs. the shipped existential ε₀-net. Deferred because Mathlib lacks the requisite algebraic number theory.
6. **Full Toffoli minimality** (Mukhopadhyay Conjecture 4.8) — the matching meet-in-the-middle *upper* bound. The *lower* bound `channelSde2_le_toffoliCost` already ships **unconditional** (Phase 6x′ Phase 2).
7. **Additional compiler alphabets** — now pure *instantiation* problems on the Phase 6u generic SU(d) substrate; sequenced by demand, not by missing infrastructure.

### Operational publication pipeline
8. **D8 bundle lift** — stand up `papers/D8/` (universal compilation, authorized 2026-05-31) and run its Stage 9/10/13 reviewer triple. This is the next operational publication step.
9. **L1 arXiv voucher** — program-level gate for the first Tier-2 PRL submissions.

### Experimental detection (multi-year, external)
10. **Polariton spontaneous Hawking radiation** — 1–2 yr horizon.
11. **Graphene Dirac-fluid sonic horizon** — Dean group, Columbia.

### HPC / numerics
12. **Vestigial-gravity Monte Carlo at L ≥ 8** — RHMC in flight; the matrix-free stencil unlocks L = 12+.

### Tracked-Prop / hypothesis discharges (need absent Mathlib infrastructure)
13. **`H_DESICompatibility`** tracked-Prop discharge (Phase 6b.2).
14. **Three residual topological hypotheses** for the generation-constraint chain — **H1** (ko-cohomology), **H3** (Adams spectral-sequence collapse), **H4** (Anderson–Brown–Peterson splitting); each needs Lean algebraic-topology infrastructure not yet in Mathlib.
15. **Two KEEP tracked Props** needing absent Mathlib infrastructure: **Kirby–Taylor Pin⁺ bordism** geometric ISO, and the **DMNO Witt-trivial ↔ Lagrangian-algebra** biconditional.

### Substrate-breadth extensions (PLANNED, authorized 2026-06-29 and 2026-07-27)

Three series of public-substrate phases extend the verified-physics core into adjacent computational-chemistry / condensed-matter / device-metrology domains, made fast-lane by the PhysLib dependency (Schmüdgen unbounded spectral theory, full CPTP/Choi/Kraus, a proven 1D tight-binding band model, Schur triangulation, POVM + hypothesis-testing). Each is its own double-letter phase (à la 6AA/6AB, independent of the unrelated single-letter 6A/6b/6c) with numeric waves. The rosters are **authorized in `PAPER_STRATEGY` (D10 + D11, 2026-06-29; D12 + the 6ED→D11 source addition, 2026-07-27)**; the remaining on-disk scaffolding (`_VALID_BUNDLE_TARGETS`, `papers/D10`+`papers/D11`+`papers/D12`) executes at **first content-lift** per `BUNDLE_LIFT_PROCEDURE` (Pipeline Invariant #14, the D6–D9 precedent), not at planning time. Phases authorized but not yet scheduled for execution.

16. **`6B*` — computational quantum chemistry & open quantum systems** → bundle **D10** (authorized 2026-06-29): **6BA** NEGF/Landauer transport (`Phase6BA_Roadmap.md`) · **6BB** Hohenberg–Kohn DFT foundations — Kato self-adjointness + HK uniqueness/variational on PhysLib spectral theory (`Phase6BB_Roadmap.md`) · **6BC** Lindblad/GKSL open-system dynamics on PhysLib CPTP (`Phase6BC_Roadmap.md`) · **6BD** Jordan–Wigner/Trotter — *DEPRIORITIZED; novelty refuted by QBlue, Rocq arXiv:2509.18583 → first-in-Lean only; bundle home D8* (`Phase6BD_Roadmap.md`).
17. **`6C*` — topological band theory & metamaterials** → bundle **D11** (authorized 2026-06-29; 6CC may attach to **D2**): **6CA** Chern number + bulk–boundary, W3 DEEP→conditional (`Phase6CA_Roadmap.md`) · **6CB** acoustic/phononic band gaps — PhysLib TB port + Rayleigh/Courant–Fischer (`Phase6CB_Roadmap.md`) · **6CC** SPT/Pin⁺ condensed-matter reframe — *consumes the existing Pin⁺ ℤ/16 arc; CONDITIONAL on the disclosed Kirby–Taylor landmark (item 15); coordinate with the active 5q.G `/goal`, do not fork; Kitaev = 2D class-D* (`Phase6CC_Roadmap.md`) · **6CD** non-Hermitian/exceptional points — PhysLib Schur + build the finite-dim JNF/EP primitive (`Phase6CD_Roadmap.md`) · **6CE** effective-medium Maxwell–Garnett — algebraic path only, two-scale is a substrate-stall (`Phase6CE_Roadmap.md`). The two deep waves (6CA W3, 6CC W1) are the only ones matching the 5qF/5qG-L2 weakness; both ship conditional/temporary (tracked-Prop landmark, **no new axiom**).
18. **`6E*` — verified device-physics metrology** → bundle **D12** (authorized 2026-07-27; **6ED → D11**): **6EA** Poisson/Gaussian discrimination floors — Bhattacharyya/Le Cam universal floor + dark-baseline optimum + kernel-checked folklore-`e^(−N_diff)` refutations + shot/thinning algebra + the PhysLib POVM/hypothesis-testing seam (`Phase6EA_Roadmap.md`; series head — execute first, widest consumption) · **6EB** ENBW/NEP/matched-filter floors — `ENBW·T ≥ 1/2` realizability + plane-transfer/quadrature algebra + matched-filter optimality (`Phase6EB_Roadmap.md`) · **6EC** electrothermal detector physics — linearized bolometer ETF, stability iff `ℒ > −1`, `(1+ℒ)` responsivity correction, phonon/Johnson NEP floors (`Phase6EC_Roadmap.md`) · **6ED** graphene electronic structure — honeycomb tight-binding, Dirac dispersion with explicit remainders, Berry phase, **Haldane concrete Chern witness** via the shipped FHS machinery, *coordinate with 6CA's gated QWZ spike* — **sources D11**, not D12 (`Phase6ED_Roadmap.md`; fully parallelizable) · **6EE** two-level control + composite readout ceilings — RWA explicit-remainder bound, signed calibration algebra, Kramers degeneracy, end-to-end fidelity ceilings (`Phase6EE_Roadmap.md`; series capstone/barrier).

---

## Completed since last update (2026-04-06 → 2026-05-31)

The following deferred/open targets from the historical register are now **DONE** (project is zero sorry, zero axioms):

- **Verified-quantum-compilation arc — COMPLETE.** Phases **6u → 6x → 6x′ → 6y → 6z** delivered the full Solovay–Kitaev / generic-SU(d) density-and-compilation substrate, including: literal Clifford+CCZ (no-T) **dense in SU(8)** (`cliffordCCZLiteral_dense`, Phase 6z, kernel-pure); the Mukhopadhyay channel-rep / Theorem 3.8 / Conjecture-3.9 chain with the **unconditional Toffoli lower bound** `channelSde2_le_toffoliCost` (Phase 6x′); the SU(d) headline cascade discharged unconditionally at the honest length exponent `log 5 / log(3/2)` (Phase 6y); and the KMM Ross–Selinger reduction (`Nonempty KMMReduction` with no axiom). Hundreds of `FKLW.*` modules in `counts.json`.
- **Phase 6v — Fault-tolerant QC (bundle D6) — COMPLETE.** `FaultTolerance.*` modules (noise model, Shor T-gate count, LDPC hashing bound, gauging-QEC, W-state QFT).
- **Phase 6w — Tensor-network demarcation (bundle D7) — COMPLETE.**
- **Bordism / topology finalizations** that previously appeared here as Tier-2 "requires mathematical depth" items have closed where a discharge path existed (the project's sorry count is now 0 and axiom count 0; the single old `gapped_interface_axiom` and the two Phase-6p DR-authority axioms are gone).
- **Counts.** 2,232 → **9,944 theorems**; 94 → **751 modules**; 33 → **0 sorry**; 1 → **0 axioms**; placeholder theorems 82 → **25**.
- **17 publication bundles total**; bundle **D8 (universal compilation) authorized 2026-05-31** (its lift is item 8 in the current register above).

> Items that remained genuinely open (Mathlib upstreaming, Ross–Selinger optimality, Toffoli *upper* bound, experimental detection, the residual topological hypotheses, and the two KEEP tracked Props) are carried forward into the current register above. The historical sections below are retained verbatim for provenance; **their counts and "Aristotle in flight" statuses are stale.**

---

## Major Milestones Achieved This Session

### Wang-Rokhlin Chain: FULLY PROVED (0 sorry, 0 axioms)
The complete derivation from spin bordism hypotheses to 3|N_f is now formally verified:
```
SpinBordismData → rokhlin_from_bordism (16|σ) → c₋=8N_f → 24|c₋ → 3|N_f
```
All 7 modules in the chain (SpinBordism, WangBridge, GenerationConstraint, ModularInvarianceConstraint, RokhlinBridge, AlgebraicRokhlin, E8Lattice) are zero sorry. The E8 counterexample (σ=8 ≢ 0 mod 16) is proved. Algebraic Serre bound (σ≡0 mod 8) is proved. The 2-factor topological gap (mod 8 → mod 16) enters as the SpinBordismData hypothesis.

### Quantum Group Chain: CORE COMPLETE (0 sorry on finite type)
All finite-type modules zero sorry: QNumber, Uqsl2, Uqsl2Hopf (66 thms), SU2kFusion, SU2kSMatrix, RestrictedUq, RibbonCategory. **Uqsl3 (Phase 5i Wave 1): First rank-2 quantum group in any proof assistant — 21 Chevalley relations, ALL PROVED, zero sorry.** **Uqsl3Hopf (Phase 5i Wave 2): COMPLETE 2026-04-14 — first rank-2 quantum group HopfAlgebra instance in any proof assistant. 0 sorry, Bialgebra + HopfAlgebra typeclass wired, all 21 Δ/ε/S relation-respect proofs closed, 4 antipode q-Serre cubics (E12/E21/F12/F21) proven, S² = Ad(K₁²K₂²) Drinfeld theorem proven.** Affine extension: Uqsl2AffineHopf 0 sorry (closed April 2026) + CoidealEmbedding 0 sorry. MTC instances 0 sorry (SU2kMTC + FibonacciMTC closed earlier).

### Tetrad Gap Equation: First Explicit Derivation
Phase 5d Wave 1-2 produced the first explicit gap equation for tetrad condensation: Δ = G·N_f·Δ·I(Δ). G_c = 8π²/(N_f·Λ²) matches V_eff exactly (proved in Lean). 20 theorems (12 proved + 8 sorry). Python solver + observables + figures complete.

---

## Items COMPLETED (promoted from Phase 6, now done)

### Drinfeld Center Z(Vec_G) ≅ Rep(D(G)) — **COMPLETED** (Phase 5b)
- 96+ theorems across 7 modules, zero sorry, zero axioms.
- **Remaining:** Abstract categorical functor `Functor.mk` (~30-50 thms).

### Wang Three-Generation Constraint — **COMPLETED** (Phase 5b + 5c)
- Full chain from bordism to 3|N_f: PROVED
- All hypothesis tracking via HYPOTHESIS_REGISTRY
- Wang-Rokhlin chain: 0 sorry across 7 modules

### U_q(sl₂) Hopf Algebra — **COMPLETE** (Phase 5c + Aristotle `79e07d55`)
- Bialgebra + HopfAlgebra instances: 66 theorems, **zero sorry**.
- Serre coproduct: PROVED by Aristotle.
- First non-trivial HopfAlgebra instance in any proof assistant.

### O_q ↪ U_q(ŝl₂) — **COMPLETED** (Phase 5c Wave 2)
- 9 theorems, zero sorry, zero axioms.

### SU(2)_k Fusion Rules — **COMPLETED** (Phase 5c Wave 3)
- 29 theorems, ALL proved by native_decide.

### S-matrix + Verlinde — **COMPLETED** (Phase 5c Wave 4 + Aristotle `78dcc5f4`)
- 16 theorems, **zero sorry**. Unitarity S·S^T=I proved for k=1,2. Verlinde formula verified.

### Restricted Quantum Group u_q(sl₂) — **COMPLETED** (Phase 5c Wave 5 + Aristotle `78dcc5f4`)
- 11 theorems, **zero sorry**.

### RibbonCategory + MTC Definitions — **COMPLETED** (Phase 5c Wave 6 + Aristotle `78dcc5f4`)
- BalancedCategory, RibbonCategory, PreModularData, ModularTensorData all defined.
- su2k1_modular, su2k2_modular: **PROVED** (Aristotle `78dcc5f4`).
- **Zero sorry.** First ribbon/MTC definitions in any proof assistant.

### E8 Lattice + Algebraic Rokhlin — **COMPLETED** (Phase 5c Wave 7A-B + Aristotle `78dcc5f4`)
- 29 theorems combined, **zero sorry**. det(E8)=1 proved by native_decide (Aristotle).
- Serre theorem σ≡0 mod 8: PROVED. E8 disproves naive algebraic Rokhlin (σ=8).

### Spin Bordism → Rokhlin — **COMPLETED** (Phase 5c Wave 7C + Aristotle `78dcc5f4`)
- 8 theorems, **zero sorry**. rokhlin_from_bordism: PROVED (Aristotle).
- wang_full_chain: PROVED (manual, omega).

### Verified Jackknife Statistics — **COMPLETED** (Phase 5c + Aristotle `78dcc5f4`)
- 5 theorems, **zero sorry**. τ_int uncorrelated, τ_int ≥ 1/2: PROVED (Aristotle).

### Tetrad Gap Equation — **COMPLETE** (Phase 5d Waves 1-2 + Aristotle `79e07d55`)
- 20 theorems, **zero sorry** (9 Aristotle, 1 disproved). gap_solution_bounded FALSE (counterexample).
- Gap solver + observables + figures complete. L=8 MC production running.

### U_q(sl₃) Higher-Rank Quantum Group — **COMPLETE** (Phase 5i Wave 1)
- **First rank-2 quantum group in any proof assistant.** 8 generators, 21 Chevalley relations, Cartan matrix A₂ = [[2,-1],[-1,2]].
- ALL 21 relation theorems PROVED, **zero sorry**. Builds in 6.4s.
- Completed without Aristotle (all proofs native). Promoted from Tier 2 → DONE.

### U_q(sl₃) Hopf Algebra Structure — **COMPLETE 2026-04-14** (Phase 5i Wave 2)
- **First rank-2 quantum group HopfAlgebra instance in any proof assistant.**
- `lean/SKEFTHawking/Uqsl3Hopf.lean` — 0 sorry, 0 errors. Full SKEFTHawking package builds clean no-cache (8396 jobs, 131 oleans).
- Bialgebra + HopfAlgebra typeclass instances wired.
- All 21 Δ/ε/S relation-respect proofs closed across Tranches A-D.
- All 4 antipode q-Serre cubics proven (E12/E21/F12/F21): commits `bf2989d` (SerreE12), `912c495` (SerreE21), `fad0edb` (SerreF12), `619dd37` (SerreF21). Palindromic Serre atom-bridge resolved.
- S² = Ad(K₁²K₂²) per generator (Drinfeld theorem) proven.
- Tranche E closing commits: `dadce3e` (per-generator eval lemmas + Bialgebra instance), `bdf0ee9` (HopfAlgebra typeclass).
- 24 per-generator evaluation lemmas added; 3 coalgebra axioms (coassoc, rTensor_counit, lTensor_counit) proven.

### SteenrodA1 Adem Relations — **PROVED** (Phase 5g)
- 3 Adem relation theorems (adem_sq1_sq1, adem_sq1_sq2, adem_sq2_sq2) proved via native_decide.
- Promoted from placeholder to substantive. Reduces placeholder count from 75 → 72.

### SU(3)_k Fusion Rules — **COMPLETE** (Phase 5i Wave 3)
- **First SU(3)_k fusion in any proof assistant.** SU(3)₁ (Z₃ fusion ring, 3 objects) + SU(3)₂ (6 anyons, Fibonacci subcategory).
- 99 theorems, ALL proved by native_decide — **zero sorry**, zero axioms.
- `lean/SKEFTHawking/SU3kFusion.lean`

### GaugingStep — **COMPLETE** (Phase 5h Waves 3-4)
- Gauging obstruction formalization: NotOnSiteSymmetry, SymmetryDisentangler, SMG phase data.
- 34 theorems, **zero sorry**, zero axioms.
- `lean/SKEFTHawking/GaugingStep.lean`

### FermiPointTopology — **COMPLETE** (Phase 5j Wave 1)
- Fermi-point topological charge: winding number, |N|=1 → U(1), |N|=2 → SU(2) gauge emergence.
- 28 theorems, **zero sorry**, zero axioms.
- `lean/SKEFTHawking/FermiPointTopology.lean`

### PolyQuotQ (Q(ζ₃) Cyclotomic) — **COMPLETE** (Phase 5i Wave 4)
- Q(ζ₃) cyclotomic field for SU(3)₁ S-matrix verification.
- 15 theorems, **zero sorry**, zero axioms.
- `lean/SKEFTHawking/PolyQuotQ.lean`

---

## Tier 1: High Value, Infrastructure Ready — Phase 5e Candidates — ⚠️ SUPERSEDED (historical)

> **SUPERSEDED (2026-05-31):** Every Tier-1 candidate below (SU(2)_k MTC instances, polariton paper, verified-statistics extension, abstract center functor, U_q(ŝl₂) Hopf) has since been completed; the live future-work list is the "Current deferred / future-work register (2026-05-31)" at the top of this file. Retained for provenance.

### A. SU(2)_k MTC Instances — **PROMOTED TO Phase 5d Wave 4**
- **Ising (SU2kMTC.lean):** ModularTensorData instance CONSTRUCTED, F^σ_{ψσψ}=-1 corrected, 5 sorry (Aristotle submitted)
- **Fibonacci (FibonacciMTC.lean):** PreModularData instance, F²=I PROVED via native_decide over QSqrt5, 3 sorry
- **QSqrt2.lean + QSqrt5.lean:** Custom number fields, all theorems proved
- First TWO verified MTCs under construction

### B. Polariton Paper — **PROMOTED TO Phase 5d Wave 5**
- c_s corrected (1.0→0.5 µm/ps), provenance resolved
- Deep research complete: 2024-2026 experiments, LKB Paris breakthrough, stimulated Hawking
- Deep research submitted: stimulated Hawking quantitative predictions
- See Phase5d_Roadmap.md Wave 5 for full scope

### C. Verified Statistics Extension — **PARTIALLY PROMOTED TO Phase 5d Waves 7+11**
- Lean: VerifiedStatistics.lean (6 thms, 4 sorry) — sample variance, Cauchy-Schwarz, N_eff
- Python: verified_analysis.py + formulas.py (jackknife, autocovariance, bootstrap CI, Γ-method, N_eff)
- **Remaining:** Bootstrap variance Lean formalization, chi-squared, more Γ-method theory

### D. Abstract Functor Center(Vec_G) ⥤ Rep(D(G)) — **PROMOTED TO Phase 5d Wave 12**
- CenterFunctor.lean: 9 thms (4 proved, 5 sorry). Functor existence, Full, Faithful, EssSurj, Equivalence.
- Uses Path B (ofFullyFaithfullyEssSurj). Deep research applied.
- **Remaining:** Full Aristotle proofs. Monoidal/braided functor upgrade.

### E. Hopf Structure on U_q(ŝl₂)
- **Prerequisite:** Uqsl2Hopf Serre coproduct resolved (3 sorry).
- **Work:** Same pattern but 6 generators + more relations. Heavy but mechanical.
- **Estimate:** ~40-60 theorems, 2-3 sessions.

---

## Tier 2: High Value, Requires Mathematical Depth — ⚠️ MOSTLY RESOLVED (historical)

> **MOSTLY RESOLVED (2026-05-31):** The Z₁₆ cobordism, non-Abelian TPF, Fermi-point, higher-rank quantum-group, and Fang–Gu items below have closed (or their genuinely-open residue is now captured as the "three residual topological hypotheses" / "two KEEP tracked Props" in the current register at the top). Retained for provenance.

### Full Z₁₆ Cobordism Proof
- Requires Atiyah-Hirzebruch + Adams spectral sequences.
- Deep research submitted: `Phase5h_chirality_3plus1d_formalizability.txt` — assessing what's formalizable vs conjectural
- **SCOPED for Phase 5h** (chirality wall deepening)

### Non-Abelian TPF Disentangler
- Open problem (TPF arXiv:2601.04304). Requires Peter-Weyl, non-Abelian Gauss law.
- **SCOPED for Phase 5h** (3+1D gauging step)

### |N| = 3 Fermi-Point → SU(3) Emergence
- Volovik-Zubkov 2014: |N|=2 → SU(2) is established for fermions
- Deep research submitted: `Phase5j_fermi_point_su2_emergence.txt`
- **SCOPED for Phase 5j** (start with |N|=2 → SU(2), then assess |N|=3)

### Higher-Rank Quantum Groups: U_q(sl_3) — **COMPLETED** (see Items COMPLETED above)
- ~~Same FreeAlgebra/RingQuot pattern as U_q(sl_2) but rank 2 Cartan matrix~~
- Deep research: `Phase5i_uq_sl3_quantum_group.txt` — fully applied
- **DONE in Phase 5i Wave 1** — 21 relations, zero sorry, zero Aristotle needed

### Fracton-Gravity Kerr-Schild Bootstrap
- Published (Afxonidis 2024), 5 obstructions persist. KerrSchild.lean (7 thms) exists. Lower leverage.

### Sparse CG for L=12+ RHMC
- Dense CG hits memory wall at L=12 (27GB). Sparse CG reduces to ~85MB.
- Deep research submitted: `Phase5g_sparse_fermion_matrix_lattice.txt`
- **PROMOTED to Phase 5g Track A** — the physics bottleneck

### Fang-Gu Torsion DM Rescue Paths — **NEW 2026-04-22 session 3**

Two narrow Lean modules that would strengthen / close the Fang-Gu kinematic-obstruction story
shipped in Phase 5x Wave 4 (see `lean/SKEFTHawking/FangGuTorsionDM.lean` + memo
`docs/dark_sector/W4_FangGu_Torsion_DM_Assessment.md`).

**Trigger (either):** (a) published FG extension computes a one-loop anomaly coefficient or a
non-equilibrium string-network cosmology; (b) Paper 17 reviewer pushes back on the kinematic
obstruction; (c) user explicitly requests strengthening. None yet fired — memo's current
framing is load-bearing for Paper 17 as-is.

#### `FangGuTraceAnomaly.lean` — trace-anomaly conditional rescue (~6 theorems)
- **Claim:** *if* one-loop anomaly data `(β, O)` for FG e-loops satisfies `β·O = −ρ`, the
  effective quantum pressure vanishes and FG-DM recovers CDM scaling.
- **Pattern:** tracked-Prop hypothesis `H_FG_Anomaly_Coefficient_MinusOne : Prop` following
  `CenterFunctor.H_CF1_center_functor` and `HiddenSectorMixedCharge.H_MixedChannelZ16Cancels`
  precedent — non-trivial (real equation on β, O), discharge requires Feynman-diagram
  computation outside Lean scope.
- **Structure:**
  - `AnomalyData` struct (β, O)
  - `quantum_trace`, `quantum_pressure`, `quantum_eos_w` defs
  - `AnomalyLinearInRho` (relates β·O to ρ linearly as in QCD trace anomaly)
  - `trace_anomaly_rescues_cdm` theorem (conditional on `AnomalyLinearInRho a (-1) ρ`)
  - `partial_rescue_is_not_dust` (obstruction persists for k ≠ −1)
  - `H_FG_Anomaly_Coefficient_MinusOne` tracked Prop
- **Mathlib needs:** none new (perfect-fluid algebra + tracked Prop pattern).
- **Session sizing:** 1 focused session (similar to FangGuTorsionDM.lean, different tracked
  hypothesis).

#### `FangGuStringGasClosure.lean` — cosmic-string-gas closure (~5 theorems)
- **Claim:** under bulk SO(3) isotropy and perfect-fluid macroscopic approximation, microscopic
  tracelessness of extended 1D defects still forces macroscopic `w = 1/3`. Cosmic-string-gas
  averaging does NOT rescue FG-DM under these assumptions. *Strengthens* the obstruction by
  closing this escape hatch.
- **Physics note (new to session 3):** the naïve "w ≈ −1/3 cosmic-string rescue" fails because
  Nambu-Goto cosmic strings have non-traceless `T^μ_μ = −2ρ`, contradicting FG's required
  microscopic tracelessness. The genuine escape — non-equilibrium string-network cosmology
  tracking correlation functions — is beyond perfect fluid and beyond current scope.
- **Structure:**
  - `AnisotropicStress` struct (ρ, T_long, T_trans)
  - `aniso_trace`, `isotropic_average` defs
  - `isotropic_traceless_forces_radiation` (closure theorem: `w_eff = 1/3`)
  - `nambu_goto_not_traceless` (concrete witness that cosmic strings can't satisfy FG)
  - `rescue_requires_anisotropy` (biconditional flagging observationally excluded case)
  - Tracked Prop `H_FG_NonPerfectFluid_Network` for the non-equilibrium-network rescue
- **Mathlib needs:** none new. Uses only elementary real arithmetic.
- **Session sizing:** 0.5 focused session (shorter than trace-anomaly; pure algebra closure).

**Both together** complete the "Paper 17 claim discipline" around FG-DM: the kinematic
obstruction (shipped) + trace-anomaly conditional (Phase 6) + string-gas closure (Phase 6)
would give a fully audited map of which FG-DM rescues are open and which are closed. Not
needed for Paper 17 draft; needed only if the FG section becomes a contested point.

---

### Discharge paths opened by Phase 5x Wave 8 (2026-04-22 session 4)

Wave 8 (`DarkSectorSynthesis.lean`) shipped seven cross-connection theorems across the
Phase 5x waves (see `docs/dark_sector/W8_Synthesis_and_CrossConnections.md`). Two items
parked there have explicit discharge paths registered below.

#### `H_VestigialRelicCarriesZ16Charge` — tracked `Prop` hypothesis

- **Parking site:** `DarkSectorSynthesis.lean` §6 (theorem `z16_vestigial_stability_under_hypothesis`).
- **Content:** the hypothesis that a vestigial relic produced by the ADW → tetrad phase
  transition carries the ℤ₁₆ anomaly charge `+3` required by the SM anomaly equation
  (W2 `hidden_sector_anomaly_value`).
- **Discharge requires (in order):**
  1. **Wave 6a** (MC extension to L = 10, 12, 16 + Binder cumulants) — confirms the
     transition order + identifies the relic class (domain wall vs monopole vs skyrmion).
  2. **Wave 6b Target 1** `adw_coset_homotopy` — computes π₀, π₁, π₂, π₃ of
     `GL(4,ℝ)/SO(3,1)`, pinning down the topological defect spectrum. Medium difficulty,
     Mathlib-available.
  3. **Phase 6 bordism infrastructure** — upgrades `Z16AnomalyComputation.dai_freed_spin_z4`
     from its existence-placeholder to a real homomorphism `Ω₅^{Spin × ℤ₄} → ZMod 16`.
     Requires APS η-invariant machinery not in Mathlib.
  4. **Bridge theorem** — maps relic's topological charge onto the ℤ₁₆ bordism invariant
     under the Dai-Freed pairing.
- **Partial discharge available now:** just Target 1 (coset homotopy) already reduces the
  hypothesis from "carries the charge" to "if the π_k image lands in the correct anomaly
  class." That is a 1-session module — registered under Wave 6b, not here.
- **Trigger:** W6a completion OR user-requested Phase 6 tour.
- **Session sizing:** 1 session for Target 1 alone; the full discharge is Phase 6 open.

#### Torsion-channel identification — modelling choice upgrade

- **Parking site:** `DarkSectorSynthesis.lean` §7 definition `channel_of_source`.
- **Content:** the assignments `DiracAxial ↦ Antisymmetric`, `FGLoopTheta ↦ Trace`,
  `NoSource ↦ PureTensor` are encoded as a definition, not derived from variational
  Lagrangians.
- **Discharge:** a Phase 6 memo (likely paired with the above `FangGuTraceAnomaly.lean`
  or its own `TorsionIrrepDerivation.lean`) that derives the channel assignments from:
  - Dirac-Lagrangian variation → Kibble-Sciama-Hehl totally antisymmetric torsion (standard)
  - FG loop-θ-term variation → trace vector torsion (FG 2021 Eq. (3.6))
- **Mathlib needs:** none new — linear algebra + Clifford algebra (already in project
  as `PauliMatrices`, `BdGHamiltonian`, etc.).
- **Trigger:** Phase 6 FG memo trigger (same as `FangGuTraceAnomaly.lean`).
- **Session sizing:** 0.5-1 session (pure algebraic decomposition + bridge to Lagrangian
  variational calculus).

---

## 33 Remaining Sorry Gaps (entire project) — ⚠️ STALE (as of 2026-04-06)

> **STALE (2026-05-31):** The project now has **0 sorry** across all 751 modules (ground truth `docs/counts.json`). Every file in the table below has since been closed. The table is retained only as a historical snapshot of the 2026-04-06 state.

| File | Count | Status |
|------|-------|--------|
| StimulatedHawking.lean | 7 | Aristotle Batch 3 |
| CenterFunctor.lean | 5 | Aristotle Batch 4 |
| CoidealEmbedding.lean | 4 | **Aristotle Batch 2 IN FLIGHT** |
| VerifiedStatistics.lean | 4 | Aristotle Batch 3 |
| Uqsl3Hopf.lean | 0 | **COMPLETE 2026-04-14** — all Δ/ε/S relation-respect + S² closed (commits `bdf0ee9`, `dadce3e`, `619dd37`, `fad0edb`, `912c495`, `bf2989d`); Bialgebra + HopfAlgebra instances wired |
| Uqsl2AffineHopf.lean | 3 | **Aristotle Batch 2 IN FLIGHT** |
| RepUqFusion.lean | 2 | Aristotle Batch 3 |
| EmergentGravityBounds.lean | 2 | Aristotle Batch 4 |
| KerrSchild.lean | 1 | Aristotle Batch 4 |
| TetradGapEquation.lean | 1 | Aristotle Batch 4 (corrected boundedness) |

**Resolved this session:**
- SU2kMTC.lean: 5→0 (native_decide over QSqrt2, convention bug fixed)
- FibonacciMTC.lean: 3→0 (native_decide over QSqrt5)

**New modules this session (all zero sorry):**
- SU3kFusion.lean: 99 thms, 0 sorry (Phase 5i W3)
- GaugingStep.lean: 34 thms, 0 sorry (Phase 5h W3-4)
- FermiPointTopology.lean: 28 thms, 0 sorry (Phase 5j W1)
- PolyQuotQ.lean: 15 thms, 0 sorry (Phase 5i W4)

**Proof quality notes:**
- Zero `set_option maxHeartbeats` in entire project (VecGMonoidal fixed via @[local instance] caching)
- Ising pentagon PROVED via native_decide over QSqrt2 (convention bug found + fixed)
- Fibonacci pentagon PROVED via native_decide over QSqrt5
- 82 placeholder theorems (`True := trivial`) tracked in PLACEHOLDER_THEOREMS (was 75; 3 SteenrodA1 Adem relations promoted to substantive; new modules added placeholders) — **now 25 as of 2026-05-31**
- 1 axiom: `gapped_interface_axiom` (SPTClassification.lean) — **now 0 axioms project-wide as of 2026-05-31**
- Automated counts: `uv run python scripts/update_counts.py` → `docs/counts.json`

---

## Deep Research Index

### Completed (results available)
| File | Location | Key Finding |
|------|----------|-------------|
| Formalizing MTCs in Lean 4 | Phase-5c/Ribbon/ | Use [BraidedCategory] prereq, ribbon derives pivotal via Drinfeld iso |
| Abstract functor construction | Phase-5c/Ribbon/ | Center(Vec_G) ⥤ Rep(D(G)) via Mathlib Functor.mk, needs ~30-50 thms |
| SU(2)_k ribbon instantiation | Phase-5c/Ribbon/ | QSqrt2/QGolden custom types, pentagon via native_decide |
| Algebraic Rokhlin + E8 | Phase-5c/Rokhlin/ | σ≡0 mod 16 is FALSE for lattices. Algebraic bound is mod 8 only |
| Z₁₆ ↔ Rokhlin bridge | Phase-5c/Rokhlin/ | 2-axiom bordism → now PROVED by Aristotle (0 axioms needed) |
| Jackknife + autocorrelation | Deferred-Background/ | Fin.sum_univ_succAbove for delete-one, Cauchy-Schwarz for |Γ| ≤ Γ(0) |
| Fracton-KS gravity | Deferred-Background/ | Already published (Afxonidis 2024), 5 obstructions persist |
| ADW + Wen tetrad gravity | Phase-5c/ | Gap equation never written down. Three workstreams: analytic, MC, formal |
| ln(1+t) < t in Lean 4 | Phase-5d/ | `Real.log_lt_sub_one_of_pos` is the key. 3-line proof. |
| Tensor product rewriting | Phase-5d/ | 4-phase strategy: unfold→expand→rewrite→collect. `tmul_mul_tmul` @[simp]. |

### Pending
| Prompt | Location | Status |
|--------|----------|--------|
| Stimulated Hawking predictions | Tasks/submitted/ | Submitted Apr 5 — quantitative formulas for Paper 7 |
| Polariton c_s primary source | Tasks/submitted/ | Submitted Apr 5 — RESOLVED (c_s corrected to 0.5 µm/ps) |

### Phase 5e (6 tasks — ALL COMPLETE)
| Topic | File | Status |
|-------|------|--------|
| Q(ζ₁₆) and Q(ζ₅) in Lean 4 | Phase5e_cyclotomic_fields_lean4.txt | SUPERSEDED — built directly |
| Ising R-matrix + hexagon data | Phase5e_ising_R_matrix_hexagon_data.txt | **COMPLETE** — all applied |
| Fibonacci R-matrix + hexagon | Phase5e_fibonacci_R_matrix_hexagon_data.txt | **COMPLETE** — all applied |
| U_q(ŝl₂) Hopf proof strategy | Phase5e_affine_hopf_proof_strategy.txt | **COMPLETE** — blocked on Aristotle |
| Higher-k S-matrix computability | Phase5e_higher_k_s_matrix_computability.txt | **COMPLETE** — k=3,4 done |
| Jones polynomial from MTC | Phase5e_jones_polynomial_from_mtc.txt | **COMPLETE** — trefoil+Hopf done |

### Phase 5f (5 tasks — ALL COMPLETE)
| Topic | File | Status |
|-------|------|--------|
| TQFT axioms in Lean 4 | Phase-5f/TQFT axioms in Lean 4.md | **COMPLETE** — partition functions verified |
| Wen effective coupling | Phase-5f/Wen's rotor model falls short.md | **COMPLETE** — coupling ratio about 1/3,100 in the mass-gap model, instanton route open |
| Two-loop NJL gap equation | Phase-5f/Two-loop NJL gap equation.md | **COMPLETE** — strict 1/N scheme leaves the gap equation unchanged by construction; corrections to G_c not known |
| Braid group + RT invariants | Phase-5f/Braid groups and RT invariants.md | **COMPLETE** — figure-eight computed |
| Genus-g partition functions | Phase-5f/Genus-g partition functions.md | **COMPLETE** — Ising+Fibonacci verified |

### Phase 5g-5j Deep Research
| Topic | File | Phase | Status |
|-------|------|-------|--------|
| Sparse/matrix-free fermion operator | Lit-Search/Phase-5g/Sparse staggered fermion matrix.md | 5g | **COMPLETE**, applied (matrix-free CG) |
| Mathlib categorical PR process | Lit-Search/Phase-5h/Contributing categorical infrastructure to Mathlib4.md | 5g/5h | **COMPLETE** (Mathlib PR guide) |
| Ising MTC F-symbols + pentagon | Lit-Search/Phase-5g/Ising MTC F-symbols and pentagon equation for Lean 4.md | 5g | **COMPLETE**, applied (pentagon fix) |
| VecGMonoidal heartbeat fix | Lit-Search/Phase-5g/Replacing inferInstance with explicit monoidal constructions for GradedObject.md | 5g | **COMPLETE**, applied |
| Paper strategy (braided MTCs) | Lit-Search/Phase-5g/Publishing the first verified braided MTCs and knot invariants.md | 5g | **COMPLETE** |
| Publication blueprint | Lit-Search/Phase-5g/CopyPublishA publication blueprint for an independent researcher across physics and formal verification.md | 5g | **COMPLETE** |
| 3+1D chirality wall formalizability | Lit-Search/Phase-5h/Mapping the 3+1D chirality wall.md | 5h | **COMPLETE** |
| U_q(sl_3) technical specification | Lit-Search/Phase-5j/U_q(sl_3) complete technical specification for Lean 4 formalization.md | 5i | **COMPLETE** (filed under 5j/) |
| |N|>1 Fermi-point → SU(2) | Lit-Search/Phase-5j/Volovik \|N\|>1 Fermi-Point → SU(2) Gauge Emergence.md | 5j | **COMPLETE** |

---

## Phase Roadmap Summary

| Phase | Focus | Roadmap | Status |
|-------|-------|---------|--------|
| 5d | Tetrad gap equation, polariton, MTC instances, QG extensions | Phase5d_Roadmap.md | 13 waves, Aristotle pending |
| 5e | Braided MTCs, knot invariants, S-matrix unitarity | Phase5e_Roadmap.md | **COMPLETE** (65 thms, 0 sorry) |
| 5f | TQFT, emergent gravity bounds, figure-eight knot | Phase5f_Roadmap.md | **COMPLETE** (36 thms, 2 sorry) |
| 5g | Matrix-free CG, Mathlib PR, paper submission | Phase5g_Roadmap.md | Track A W1-2 COMPLETE, W3 BLOCKED. Track B/C not started. Deep research COMPLETE. |
| 5h | Chirality wall 3+1D formalization | Phase5h_Roadmap.md | Track A W1-2 COMPLETE (SPT, 15 thms + 1 axiom). **Track B W3-4 COMPLETE** (GaugingStep.lean, 34 thms, 0 sorry). Track C not started. |
| 5i | U_q(sl_3) higher-rank quantum groups | Phase5i_Roadmap.md | **W1 COMPLETE** (Uqsl3.lean, 21 thms, 0 sorry). **W2 Stage 3** (Uqsl3Hopf.lean, 4 sorry). **W3 COMPLETE** (SU3kFusion.lean, 99 thms, 0 sorry). W4 partially started (PolyQuotQ.lean, 15 thms, 0 sorry). W4 BLOCKS Mathlib PR. |
| 5j | Fermi-point gauge emergence | Phase5j_Roadmap.md | **W1 COMPLETE** (FermiPointTopology.lean, 28 thms, 0 sorry). W2-3 NOT STARTED. Deep research COMPLETE. |
| 6 | HPC-dependent (L=12-20, Walker-Wang) | Phase6_Roadmap.md | Deferred (sparse CG may eliminate L=12-16 need for HPC) |

---

*Historical footer (April 6, 2026): 2232 theorems (2150 substantive + 82 placeholder), 1 axiom, 94 modules, 33 sorry. Retained for provenance — superseded by the current footer below.*

*Updated May 31, 2026. **9,944 theorems (9,919 substantive + 25 placeholder), 0 axioms, 751 modules, 0 sorry** (ground truth `docs/counts.json`, generated 2026-05-30). Zero heartbeat overrides. The verified-quantum-compilation arc (Phases 6u→6x→6x′→6y→6z), Phase 6v (fault-tolerant QC, bundle D6), and Phase 6w (tensor-network demarcation, bundle D7) are all COMPLETE; bundle D8 (universal compilation) authorized 2026-05-31; 17 publication bundles total. Live future-work list = "Current deferred / future-work register (2026-05-31)" near the top of this file.*

---

## Append-only addendum: 2026-04-28 Phase 6 gap-analysis register

*Appended 2026-04-28 | Source: `temporary/Research-Overview/research_overview_analysis.md` (2026-04-28 program-wide gap analysis). The 2026-04-28 Phase 6 gap analysis surfaced six items missing from active roadmaps; four were spun out as new Phase 6{j,k,l,m} roadmaps and three were appended to existing phases. This addendum documents the new register.*

### New roadmaps created 2026-04-28

| Phase | Title | Scope | Trigger |
|-------|-------|-------|---------|
| **6j** | Holographic Correspondence Deepening | RT bulk minimal-surface (Lewkowycz-Maldacena replica trick) on MTC substrate; CH modular Hamiltonian DERIVATION from MTC; HP scrambling-time quantitative tightening; holographic c-function | Phase 6c.5 tracked-Props promote to derived theorems |
| **6k** | Quark Rung — CKM and Flavor Constraints on the SK-EFT Substrate | Top in scalar-rung; b/c/s in intermediate bands; light-quark hierarchy fall-through; CKM unitarity-triangle apex; CP-violating phase δ_CKM | Phase 5z architecture extended to quarks (parallel to W1 scalar / W2 Majorana) |
| **6l** | Strong-CP θ̄ Direct Dynamics | ℤ_16-anomaly route to θ̄ smallness; substrate-derived axion (PQ analog); substrate instanton spectrum; θ-vacuum thermodynamics | Sharpens Phase 6c.1's Zhitnitsky absorption ("θ must be small") to derivation ("θ becomes small via mechanism Y") |
| **6m** | Untested Dark-Energy Mechanism Probes | Causal-set DE (Track A); entropic-gravity DE (Track B); Jacobson-thermodynamic-GR DE (Track C); each as a Phase-5y-style 6-round probe | Extends `ARCHITECTURE_SCOPE.md` Layer 3 dark-sector boundary beyond Volovik-family closure |

### Append-only waves added to existing phases 2026-04-28

| Phase | Wave label | Goal | Status |
|-------|-----------|------|--------|
| **5q** | Wave H (sub-waves H.1, H.3, H.4, H.5) | Discharge H1 ko-cohomology, H3 Adams-spectral-sequence collapse, H4 Anderson-Brown-Peterson splitting; final master-synthesis theorem `three_generations_axiom_free` | GATED on Mathlib milestones M1/M2/M3 |
| **5o** | Wave 5 (sub-waves 5.1–5.6) | Mathlib upstream PR cycle for the 114-theorem lean-tensor-categories library | GATED on Mathlib relationship-building (Zulip introduction + AI-content disclosure conversation) |
| **5u** | Wave 21 (sub-waves 21.1–21.4) | Polariton experimental-partnership formalization with Paris LKB group (device-parameter audit, 1-page experimental proposal, outreach loop, conditional joint paper) | OPEN — awaiting user authorization Gate U.21 |

### Items not given roadmap homes (Tier 3 register, no roadmap planned)

These remain in the deferred-targets register but have no active roadmap:
- Cosmic censorship conjecture itself (may become Phase 6g.7 if pursued).
- Quantum-corrected effective action two-loop + higher fermion-determinant corrections (Phase 6e out-of-scope).
- Anthropic / cosmological-selection mechanisms for fundamental constants (outside SK-EFT scope by design).
- Tensor-network holographic codes (MERA) — adjacent literature; only touched obliquely by Phase 6j.
- Dark-energy "modified gravity" routes (f(R), DGP, massive gravity) — outside SK-EFT substrate scope.

### Reading order for the new roadmaps

A reasonable execution priority — though all four new roadmaps can run autonomously after their respective gates open:

1. **Phase 5o Wave 5** (Mathlib upstream) — highest leverage outreach; multi-month elapsed; start asynchronously now.
2. **Phase 5u Wave 21** (polariton outreach) — second highest leverage; multi-month elapsed; start asynchronously after Paper 12 is at the readability bar.
3. **Phase 6j** (holographic deepening) — natural continuation of shipped Phase 6c.4-6c.5; estimated 17–25 PM.
4. **Phase 6l** (strong-CP θ̄ dynamics) — sharpens Phase 6c.1; estimated 12–18 PM.
5. **Phase 6k** (quark rung) — extends Phase 5z architecture; estimated 14–22 PM.
6. **Phase 6m** (untested DE mechanisms) — extends Phase 5y methodology; estimated 18–26 PM (review-paper-flavored).
7. **Phase 5q Wave H** (three-generations finalization) — passive tracking; activates only on Mathlib milestones.

*2026-04-28 addendum closes here. Original Phase 6 Deferred Targets register continues unchanged above.*
