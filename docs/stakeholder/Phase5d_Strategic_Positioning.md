# Phase 5d: Strategic Positioning

*April 2026 | SK-EFT Hawking Project*

## Research Landscape

### Emergent Gravity: First Quantitative Test

The ADW mechanism (Akama 1978, Diakonov 2011, Wetterich 2005) is a 45-year-old idea that has never been subjected to a quantitative lattice test. The gap equation derived in Phase 5d is the first step toward such a test. The critical coupling G_c ~ 40 in lattice units (matching the 2D Vladimirov-Diakonov finding) is testable with current RHMC infrastructure. L=8 production is running.

No competing group has this combination: explicit gap equation + Lean formalization + production MC code + formally verified statistical estimators. The VEV curve, phase boundary, and vestigial window width are all computable predictions. Publication value is present regardless of outcome (positive confirmation or quantitative no-go).

### Polariton Analog Hawking: First Mover Advantage

The 2025 LKB Paris demonstration of programmable horizons eliminates all experimental prerequisites except the measurement itself. Our reservoir-corrected predictions (Paper 12) are the only ones incorporating: (a) the c_s correction from actual measurements rather than theoretical projections, (b) the stimulated detection pathway quantified with SNR estimates, and (c) full provenance tracking through a verified pipeline.

The field is competitive: Carusotto (Trento), Snoke (Pittsburgh), and the LKB group are all active. Our advantage is the computation+verification infrastructure, not the experimental side. The predictions in Paper 12 could directly inform the LKB measurement program.

### Quantum Group Formalization: No Competition

No other group worldwide has any quantum group structure in a proof assistant. The Hopf algebra instance (66 theorems, zero sorry) is a first. The extension to affine quantum groups, coideal subalgebras, restricted quantum groups, and MTC instances extends this lead. The verified Fibonacci F-matrix is directly relevant to the topological quantum computing community (Microsoft Station Q, Google Quantum AI).

## Publication Strategy

| Paper | Status | Target | Timeline |
|-------|--------|--------|----------|
| Paper 5 (ADW gap) | Updated with gap equation | PRD | After MC results |
| Paper 6 (vestigial) | Being rewritten around sign-invariant observables (issue 474) | PRD | After the rewrite |
| Paper 11 (quantum group) | Updated with Waves 6,9,10 | Communications in Mathematical Physics | Ready for submission |
| Paper 12 (polariton) | Draft complete, claims review running | PRL | After human provenance verification |

## Risk Assessment

### Positive risks (upside scenarios)
- A lattice study of invariant quantities finds metric order. The averaged tetrad is not invariant under a local sign symmetry of the lattice model, so it is not an order parameter (issue 474). A Binder crossing of the averaged tetrad would not be evidence for condensation
- Polariton experimentalists use our predictions -> direct experimental validation of EFT corrections
- Aristotle resolves all 22 sorry -> first complete MTC instances in any proof assistant

### Negative risks (downside scenarios)
- L=8 MC shows no order in the invariant metric. This does not test the continuum gap equation, because the lattice model has a sign symmetry that the gap equation does not have
- Vestigial window unresolvable at L<=8 -> need L>=16 (resource-limited)
- Polariton c_s has additional corrections we haven't accounted for -> predictions off by factor

### Structural limitations (known)
- Grassmann-bosonic incompatibility prevents full emergent fermion bootstrap
- Nielsen-Ninomiya doubling means emergent fermions are non-chiral
- Spin-connection gap: Wen models produce U(1), not SO(3,1)
- Cosmological constant problem not addressed

## What Comes Next

1. **Retrieve Aristotle results** (22 sorry across 6 modules) and integrate
2. **Analyze L=8 MC data** with verified statistics when complete
3. **Start L=6 RHMC** when cores free (finite-size scaling)
4. **Submit Paper 11** (quantum group) after theorem count is finalized
5. **Submit Paper 12** (polariton) after human provenance verification
6. **Phase 5e candidates**: Abstract functor Center(Vec_G) -> Rep(D(G)), full braided MTC with R-matrix
