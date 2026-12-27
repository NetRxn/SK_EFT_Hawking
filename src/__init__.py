"""SK-EFT Hawking: Dissipative EFT Corrections to Analog Hawking Radiation.

A unified project encompassing:
  - Phase 1 (first-order): Two transport coefficients (gamma_1, gamma_2),
    frequency-independent delta_diss = Gamma_H/kappa correction.
  - Phase 2 (second-order): Two additional coefficients (gamma_{2,1}, gamma_{2,2}),
    frequency-dependent omega^3 spectral distortion, WKB mode analysis.
  - Phase 3 (third-order + gauge erasure + exact WKB + ADW gravity):
    * Third-order EFT with parity alternation theorem.
    * Non-Abelian gauge erasure theorem (universal structural result).
    * Exact WKB connection formula (modified unitarity, FDR noise floor).
    * ADW mean-field gap equation (qualified positive: 2 massless gravitons).
  - Phase 4 (experimental predictions + vestigial gravity + fracton + backreaction):
    * Platform-specific spectral prediction tables for 3 BEC experiments.
    * Vestigial gravity numerically confirmed (mean-field + Euclidean MC).
    * Fracton hydrodynamics as alternative Layer 2 (exponentially more UV info).
    * Backreaction: acoustic BHs cool toward extremality (opposite Schwarzschild).
    * Chirality wall: conditional breach (TPF evades 2/4 GS conditions).
    * GL phase classification: B-phase ground state, A-phase unstabilizable.
    * Routes closed: non-Abelian fracton (4 obstructions), fracton-gravity
      bootstrap (60% gap), both formally verified.

  - Phase 5 (analytical completion + chirality wall + Layer 1 formalization):
    * Kappa-scaling test predictions for all BEC platforms.
    * Polariton Tier 1 predictions (10^10× hotter T_H).
    * 4D fermion-bag Monte Carlo framework (independent-site runs, not evidence for a phase).
    * Chirality wall: GS 9 conditions formalized, TPF evasion machine-verified.
    * Lattice Hamiltonian framework: BZ compact, ℓ²(ℤ) ∞-dim, round discontinuous.
    * Layer 1 categorical infrastructure: PivotalCategory, SphericalCategory,
      SemisimpleCategory, FusionCategory (first-ever in any proof assistant).
    * First fusion category formalization: Vec_G, Rep(S₃), Fibonacci verified.
    * First Drinfeld double formalization: D(G), gauge emergence, chirality limitation.

  - Phase 5a (chirality wall formalization — Onsager algebra + Z₁₆ + GT):
    * Onsager algebra: Dolan–Grady and Davies presentations, Chevalley
      coefficient identities, and scalar Davies rescaling.
    * Z₁₆ axiomatized framework: Pin⁺ bordism axiom, super-modular categories,
      16-fold way, chirality strengthening (mod 8 → mod 16), anomaly cancellation.
    * A(1) Steenrod subalgebra: 8-dim F₂-algebra, Adem relations, Ext→Z₁₆.
    * GT lattice chiral fermion: Pauli matrices, Wilson mass, BdG Hamiltonian,
      [H,Q_A]=0 central theorem, non-on-site classification, and the
      positive-node charge Lie closure. The continuum chiral anomaly
      requires an independent representation input.

  - Phase 5b (SM anomaly + Drinfeld center + modular generation + quantum group):
    * SM anomaly in Z₁₆: fermion data, anomaly index, hidden sector theorem.
    * Drinfeld center: toric code, D(S₃) non-abelian, center equivalence.
    * Modular generation constraint: framing anomaly → N_f ≡ 0 mod 3.
    * First quantum group: U_q(sl₂) via FreeAlgebra+RingQuot, zero axioms.

  - Phase 5c (Hopf algebra + SU(2)_k + ribbon/MTC + E8 + Rokhlin + statistics):
    * First Hopf algebra in a proof assistant: U_q(sl₂) coproduct/counit/antipode.
    * SU(2)_k fusion at k=1,2,3: Ising, Fibonacci by native_decide.
    * Affine quantum group U_q(sl_2 hat), restricted u_q(sl₂).
    * SU(2)_k S-matrices + Verlinde formula, ribbon/MTC category definitions.
    * E8 lattice verification: Rokhlin gap, Serre bound.
    * Algebraic Rokhlin (Serre σ≡0 mod 8), spin bordism → Rokhlin → Wang chain.
    * First verified statistical estimators: jackknife, autocorrelation.

Lean 4 formalization: 3021 theorems (2942 substantive + 79 placeholder), 1 axiom, 133 modules. 0 sorry project-wide.
Aristotle automated theorem prover: 322 theorems proved across 44 runs.
First machine-checked Ext computation over any Steenrod subalgebra (Phase 5q).
First quantum group + Bialgebra + HopfAlgebra typeclass instances on U_q(sl₃)
in any proof assistant (Phase 5i Wave 2 / Tranche E, 2026-04-14).
First per-generator squared-antipode identity on U_q(ŝl₂) in a proof assistant
(Phase 5e Waves 7-8, 2026-04-15) — the affine analog, where no global Ad(K)
is possible because the affine Cartan matrix is rank-deficient.

Subpackages:
    src.core          -- Shared infrastructure (transonic solver, Aristotle, viz)
    src.first_order   -- First-order specific analysis
    src.second_order  -- Second-order enumeration, coefficients, WKB (perturbative)
    src.gauge_erasure -- Non-Abelian gauge erasure theorem
    src.wkb           -- Exact WKB connection formula + backreaction
    src.adw           -- ADW gap equation + Ginzburg-Landau phase classification
    src.experimental  -- Platform-specific experimental prediction package
    src.chirality     -- Chirality wall synthesis (TPF vs GS analysis)
    src.vestigial     -- Vestigial gravity lattice simulation (MC + mean-field)
    src.fracton       -- Fracton hydrodynamics, gravity connection, non-Abelian
"""
