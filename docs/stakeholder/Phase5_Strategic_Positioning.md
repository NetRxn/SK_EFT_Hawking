# Strategic Positioning: Phase 5 within the Broader Program

## How Formal Verification, Categorical Infrastructure, and Production MC Reshape the Research Direction

**Date:** March 29, 2026
**Context:** This memo extends the Phase 4 Strategic Positioning document to cover Phase 5. It connects the results to the three structural walls, the publication strategy, and the experimental roadmap.

---

## Phase 5's Strategic Value

Phase 4 validated numerically, closed dead ends, and built the experimental bridge. Phase 5 does something qualitatively different: it **establishes formal verification firsts, and builds foundational mathematical infrastructure**. The combination of machine-checked lattice chiral fermion analysis + first-ever fusion category formalization positions this work at the intersection of three communities: analog gravity experimentalists, lattice field theorists, and formal verification researchers.

---

## Five Strategic Firsts

### 1. First Formal Verification in Lattice Chiral Fermion Literature

**What:** 55 theorems across 3 Lean modules formalizing the Golterman-Shamir no-go conditions and TPF evasion. Machine-checked by `lake build` (zero sorry). 7/9 conditions encoded as substantive Lean propositions using Mathlib infrastructure (ExteriorAlgebra for fermionic Fock space, spectral gap, ground state invariance, resolvents).

**Why it matters strategically:** The GS-TPF compatibility question has been debated informally for years with no engagement between the communities. By formalizing both sides in a shared mathematical framework (Lean 4), we provide the first machine-checkable analysis. This is publishable independently of the rest of the SK-EFT program — in CPC, PRD, or a formal methods venue.

**Audience:** Lattice field theorists (particularly the GS and TPF groups), formal verification community, mathematical physics.

### 2. First Pivotal/Spherical/Fusion Category Formalization in Any Proof Assistant

**What:** 78 theorems defining PivotalCategory, SphericalCategory, CategoricalTrace, SemisimpleCategory, FusionCategoryData, and FSymbolData in Lean 4. Verified for Vec_{ℤ/2}, Vec_{ℤ/3}, Rep(S₃), and Fibonacci. All fusion associativity proofs automated by Aristotle.

**Why it matters strategically:** The fusion category hierarchy (pivotal → spherical → fusion → ribbon → modular) is a foundational structure in topological quantum computation, TQFT, and condensed matter theory. No proof assistant had any of these definitions. This positions the project as the first to bridge categorical quantum algebra and formal verification — a genuine contribution to the formalization of mathematics, not just physics.

**Audience:** Formalization community (Lean/Mathlib), topological quantum computation, category theorists.

### 3. First Drinfeld Double Formalization

**What:** D(G) with twisted multiplication, conjugation action, anyon counting. Gauge emergence theorem Z(Vec_G) ≅ Rep(D(G)) stated. Chirality limitation proved. Layer 1→2→3 bridge formalized.

**Why it matters strategically:** The Drinfeld double is the algebraic engine of Dijkgraaf-Witten gauge theory — the simplest topological gauge theory. Formalizing it connects our gauge erasure theorems (Phase 3) to their categorical origin, completing the three-layer architecture with formal verification at every level.

### 4. Vestigial MC Framework with Weingarten Integration

**What:** Full SO(4) Weingarten multi-channel bond coupling (fundamental + adjoint representation channels) implemented and Lean-verified (14 theorems, zero sorry, Aristotle-proved). The product-form runs used independent sites and are not evidence for a vestigial phase.

**Why it matters strategically:** This is the first lattice MC framework for the ADW model with correct SO(4) gauge integration physics. The Weingarten integrals are formally verified. In the lattice model with an auxiliary tetrad field, the averaged tetrad is zero by a local sign symmetry and is not an order parameter. The massless model has no critical coupling. The invariant quantities that can show order, the diagonal part of the traceless metric and products of the field on one link, show no sign of it at the sizes studied. The exact statements are proved in `VestigialLatticeWeight.lean` and `VestigialOrderParameter.lean`; see Paper 6 and issue #474.

### 5. Polariton Platform with 10^10× Temperature Advantage

**What:** Tier 1 EFT predictions for exciton-polariton condensates with T_H ~ 1 K (vs 0.35 nK for BEC). Spectral signature identified: cavity dissipation is frequency-independent, EFT phonon dissipation scales as ω^n.

**Why it matters strategically:** The polariton platform radically changes the experimental accessibility landscape. Where BEC experiments require nK-level temperature control, polariton Hawking operates at ~1 K. The Paris group (Bramati-Jacquet) has demonstrated horizons and may attempt stimulated Hawking measurement in 2026-27.

---

## Updated Three-Wall Strategic Assessment

| Wall | Phase 4 Status | Phase 5 Status | Next Step |
|------|---------------|----------------|-----------|
| **1. Non-Abelian Gauge** | Fracton route closed, standard hydro erases | Categorical foundation: Z(C) doubled → gauge erasure is a theorem of categorical algebra | Wave 4D: Fermi-point topological invariant (blocked by Bott periodicity) |
| **2. Einstein Gravity** | First lattice study of vestigial gravity | Weingarten integrals Lean-verified; no lattice evidence for the phase | A lattice model with a second scale and invariant order parameters |
| **3. Chirality** | 2/4 GS conditions evaded (informal) | 5/9 GS conditions formally violated; first machine-checked analysis; chirality limitation theorem | Paper 7 submission; engage GS/TPF communities |

---

## Publication Strategy

### Paper 7: Chirality Wall Formal Verification (Target: PRD or CPC)
- First formal verification in lattice chiral fermion literature
- 55 theorems, zero sorry, Aristotle-assisted proofs
- Self-contained: doesn't require the rest of the SK-EFT program
- Companion: technical + stakeholder notebooks

### Categorical Infrastructure (Target: Mathlib PR or ITP conference)
- PivotalCategory, SphericalCategory, FusionCategory definitions
- First fusion category formalization in any proof assistant
- Could be submitted as Mathlib contribution independently

### Vestigial MC (Target: PRD or JHEP)
- Paper 6 states what a lattice test can show, with proofs
- The next step is a model with a second scale

---

## Experimental Engagement Priorities

1. **Heidelberg (Oberthaler group):** Best apparatus for kappa-scaling test. Not currently pursuing Hawking, but our platform-specific predictions lower the barrier. Contact with concrete experimental protocol.

2. **Paris polariton (Bramati-Jacquet):** Most active experimental effort. Horizons demonstrated (PRL 2025). Tier 1 predictions ready; Tier 2 requires data collaboration.

3. **Trento spin-sonic (Carusotto-Ferrari):** Blueprint published, ERC funded, timeline ~2028-31. Our spin-sonic enhancement (×100 in δ_diss) is directly relevant.

4. **QSimFP consortium:** Quantum simulation of fundamental physics. Our formally verified predictions package is exactly the type of theory input they need.

---

## Program Maturity Assessment

Phase 5 marks a qualitative shift in the program's maturity:

- **Phases 1-2:** Theoretical development (corrections, counting, spectral formulas)
- **Phase 3:** Structural mapping (gauge erasure, WKB connection, ADW gap equation)
- **Phase 4:** Numerical validation + experimental bridge
- **Phase 5:** Formal verification + categorical foundations + production MC

The project now has:
- 429 machine-checked theorems (99 by Aristotle automated prover across 27 runs)
- 1014 automated tests with 14/14 validation checks
- First-ever categorical infrastructure for topological phases in a proof assistant
- Platform-specific experimental predictions for 4 platforms (3 BEC + polariton)

The research is positioned for Phase 6: HPC-scale MC, experimental collaboration, and community engagement with the chirality wall formal verification.
