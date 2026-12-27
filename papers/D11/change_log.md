# Bundle D11 — Change Log

_Initial bookkeeping created 2026-07-30T21:52:22Z by `scripts/bundle_source_manifest.py`. Append history accumulates as `scripts/bundle_append.py` invocations land._

## 2026-07-30 — Lift-section from `D11_initial_draft` (§1)

- Source title: Kernel-Verified Topological Band Theory & Metamaterial Substrate
- Lift action: Lift-section
- Insertion point: §1
- Stage-13 redo required: yes
- Notes: Sourceless synthesis: substrate is 22 Lean modules across Phases 6CA (FHS lattice Chern), 6CB (acoustic/phononic band gap), 6CD (non-Hermitian exceptional points), 6CE (effective-medium homogenization, algebraic path only), 6ED (graphene band structure incl. the concrete Haldane Chern witness); no per-paper-draft sources. First content-lift of the 2026-06-29-authorized D11 bundle (6ED admitted 2026-07-27). Thread (i) scoped to finite-lattice FHS Chern: Berry curvature and bulk-boundary are DEFERRED, not conditional - PAPER_STRATEGY.md corrected 2026-07-30 to match the tree.

## 2026-12-27: Haldane lattice-to-continuum result, claim corrections, prior art (#527)

- §6.4 and Table I added: continuum Chern numbers at `m = 1, 5, 6`, certifying meshes, and the `4 × 4`
  failure at `m = 5`. The abstract, introduction and conclusion lead with this result.
- Prior art replaced. The paper makes no claim of priority; the search record is on #527.
- Wording aligned with the theorem statements: isospectral bilayer, chart formula, PT eigenvalues,
  eigenvalue splitting, Fermi velocity, scope of the effective-medium and phononic results.
- Admissibility: at `m = 5` the `4 × 4` link data satisfy the FHS admissibility condition and the
  lattice value is still wrong, so that condition on sampled links is not a certificate.
- Pins moved to Mathlib `fc4f59e5` and PhysLib `75b21373`.
- Fifteen theorems added to the declared apex set. Bundle counts must be regenerated from a full build.
- Stage-9, Stage-10 and Stage-13 reviews predate this text and must be repeated.
- Fig. 4 (`d11_fig3_haldane_chern.png`) shows the continuum values beside the `4 × 4` ones; Figs. 2 and 4
  re-rendered.
- Open before submission: regenerate the module, line and theorem counts after a full build, since the
  Haldane comparison modules join the import closure.
