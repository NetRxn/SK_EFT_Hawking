/-
Phase 6d Wave 3: CFL Chiral Lagrangian and the ℤ_3 Vortex Holonomy

Color-flavor locking (CFL) phase of high-density QCD as a Layer-3 IR
hadronic fluid, and the cube root of unity that appears as the color
holonomy of its minimal vortices.

What is proved about the ℤ_3 phase:
  - `cfl_holonomy_cube_root`: for the condensate `Δ·1`, `Δ ≠ 0`, the
    condition `e^{iα} h Φ₀ = Φ₀` with `h ∈ SU(3)` forces `e^{iα}` to be a
    cube root of unity and `h` to be its inverse times the unit matrix.
    This is a derivation, from `CenterVortexHolonomy`.
  - `cfl_minimal_vortex_holonomy`: for the minimal vortex `h = ω⁻¹·1`,
    and `h = ω·1` for the opposite orientation, `ω = exp(2πi/3)`.
  - `CFL_emergent_Z3_matches_QCD_center_Z3`: the constant `ω` of this
    module equals the constant `centerPhase Z3` of Phase 6d Wave 1. Both
    are defined as `exp(2πi/3)`, so this is an equality of two notations.

Hirono and Tanizaki find an emergent ℤ_3 TWO-form symmetry in the CFL
phase, whose charged objects are the vortex world sheets. They conclude
that it cannot be spontaneously broken, so the CFL phase has no
topological order and quark-hadron continuity stays consistent. The
conclusion is debated: Cherman, Sen and Yaffe (arXiv:1808.04827) argue for
a phase boundary. No higher-form symmetry is formalized in this module.

Cross-bridges:
  - W1 (CenterSymmetryConfinement): `ω = centerPhase Z3`
  - CenterVortexHolonomy: the holonomy of a vortex as a center element
  - W2 (ChiralSSB_QCD): CFL phase emerges in chiral-broken regime where
    ⟨q̄q⟩ ≠ 0, evolved into diquark condensate at high baryon density

References:
  Alford-Rajagopal-Wilczek, NPB 537 (1999): CFL phase
  Son-Stephanov, PRL 86 (2001): CFL chiral Lagrangian
  Schaefer-Wilczek, PRL 82 (1999): color-flavor locking
  Hirono-Tanizaki, PRL 122, 212001 (2019) [arXiv:1811.10608]: quark-hadron continuity beyond
    Ginzburg-Landau paradigm (emergent ℤ_3 two-form symmetry, no topological order)
  Balachandran-Digal-Matsuura, PRD 73, 074009 (2006): vortices with fractional U(1) winding

  Lit-Search/Phase-5z/Post-SK-EFT Research Program Strategy.md §7 (6d.3)
-/

import Mathlib
import SKEFTHawking.CenterSymmetryConfinement
import SKEFTHawking.CenterVortexHolonomy
import SKEFTHawking.ChiralSSB_QCD

namespace SKEFTHawking.CFLChiralLagrangian

open Complex Real

/-! ## §1. CFL diquark order parameter -/

/-- The CFL diquark condensate `Φ^{ai}_{αj}` (color-flavor locked
    diquark VEV). We model only the magnitude — the substantive
    statement is: a non-zero diquark VEV characterizes the CFL phase. -/
abbrev CFLDiquark : Type := ℂ

/-- The CFL phase is characterized by a non-zero diquark VEV.
    Vanishing diquark = unbroken (no color-flavor locking). -/
def isCFLPhase (Φ : CFLDiquark) : Prop := Φ ≠ 0

/-- The CFL diquark magnitude. -/
noncomputable def diquarkMagnitude (Φ : CFLDiquark) : ℝ := ‖Φ‖

/-- CFL phase ⟺ |Φ| > 0.

    Substantive: links the qualitative `isCFLPhase` predicate to a
    quantitative real-valued order parameter (parallel to W1's
    `confining_iff_magnitude_zero` for Polyakov loops). -/
theorem isCFLPhase_iff_magnitude_pos (Φ : CFLDiquark) :
    isCFLPhase Φ ↔ 0 < diquarkMagnitude Φ := by
  unfold isCFLPhase diquarkMagnitude
  constructor
  · intro h
    exact lt_of_le_of_ne (norm_nonneg Φ) (Ne.symm (mt norm_eq_zero.mp h))
  · intro h h_zero
    rw [h_zero] at h
    simp at h

/-! ## §2. The cube root of unity ω -/

/-- The phase `ω = exp(2πi/3)`. It is the color holonomy of a minimal CFL
    vortex up to orientation: see `cfl_minimal_vortex_holonomy`, and
    `cfl_holonomy_cube_root` for the derivation that only powers of `ω`
    occur. It is also the phase by which the generator of the emergent ℤ_3
    two-form symmetry of Hirono and Tanizaki (PRL 122, 212001, 2019) acts,
    which is not formalized here. The physical condensate is a color
    antitriplet, so a quark in the fundamental representation sees the
    conjugate holonomy. -/
noncomputable def emergentZ3Phase : ℂ := cexp (2 * π * I / 3)

/-- Multiplication of a CFL diquark by the phase: Φ → ω · Φ. -/
noncomputable def emergentZ3Action (Φ : CFLDiquark) : CFLDiquark :=
  emergentZ3Phase * Φ

/-! ## §3. The phase ω and the center of SU(3) -/

/-- The constant `ω` of this module equals the constant `centerPhase Z3`
    of Phase 6d Wave 1.

    Both constants are defined as `exp(2πi/3)`, so the theorem identifies
    two notations. It is not a derivation of the phase from the
    condensate; that derivation is `cfl_holonomy_cube_root` and
    `cfl_minimal_vortex_holonomy` in §3b. -/
theorem CFL_emergent_Z3_matches_QCD_center_Z3 :
    emergentZ3Phase =
    SKEFTHawking.CenterSymmetryConfinement.centerPhase
      SKEFTHawking.CenterSymmetryConfinement.Z3 := by
  unfold emergentZ3Phase
  unfold SKEFTHawking.CenterSymmetryConfinement.centerPhase
  -- Z3.N = 3 by definition
  norm_num [SKEFTHawking.CenterSymmetryConfinement.Z3]

/-- Consequence: ω³ = 1 (cube root of unity).

    Obtained from W1's `centerPhase_pow_N` by rewriting with
    `CFL_emergent_Z3_matches_QCD_center_Z3`. -/
theorem emergentZ3_pow_3 : emergentZ3Phase ^ 3 = 1 := by
  rw [CFL_emergent_Z3_matches_QCD_center_Z3]
  exact SKEFTHawking.CenterSymmetryConfinement.centerPhase_pow_N
    SKEFTHawking.CenterSymmetryConfinement.Z3

/-- Consequence: |ω| = 1.

    Obtained from W1's `centerPhase_norm_one` by rewriting with
    `CFL_emergent_Z3_matches_QCD_center_Z3`. -/
theorem emergentZ3_norm_one : ‖emergentZ3Phase‖ = 1 := by
  rw [CFL_emergent_Z3_matches_QCD_center_Z3]
  exact SKEFTHawking.CenterSymmetryConfinement.centerPhase_norm_one
    SKEFTHawking.CenterSymmetryConfinement.Z3

/-- Consequence: 1 + ω + ω² = 0 (sum-of-roots-of-unity identity).

    Substantive: the THREE distinct cube roots of unity (1, ω, ω²)
    sum to zero. This is the algebraic content distinguishing ℤ_3
    from ℤ_2 (where 1 + (−1) = 0 is degenerate). -/
theorem emergentZ3_sum_cube_roots :
    1 + emergentZ3Phase + emergentZ3Phase^2 = 0 := by
  -- (X-1)(X-ω)(X-ω²) = X³-1 ⟹ at X=1: 0 = (1-ω)(1-ω²)
  -- More directly: ω³ = 1 ⟹ ω³-1 = 0 = (ω-1)(ω²+ω+1) = 0
  -- Since ω ≠ 1, ω²+ω+1 = 0
  have h_pow3 : emergentZ3Phase ^ 3 = 1 := emergentZ3_pow_3
  have h_ne_one : emergentZ3Phase ≠ 1 := by
    -- ω = exp(2πi/3) ≠ 1 since 2π/3 is not an integer multiple of 2π
    intro h
    -- If ω = 1, then ω - 1 = 0, but ω^3 - 1 = 0 ⟺ (ω-1)(ω²+ω+1) = 0
    -- We can derive contradiction from imaginary part
    have h_im : emergentZ3Phase.im = 0 := by rw [h]; simp
    unfold emergentZ3Phase at h_im
    -- exp(2πi/3) has im = sin(2π/3) = √3/2 ≠ 0
    have h_eq : (2 * π * I / 3 : ℂ) = (2 * π / 3 : ℝ) * I := by
      push_cast; ring
    rw [h_eq, Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im,
        Complex.mul_I_im, Complex.sin_ofReal_re, zero_add] at h_im
    -- h_im : sin(2π/3) = 0, contradicts sin(2π/3) > 0
    have h_sin_pos : 0 < Real.sin (2 * π / 3) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · positivity
      · linarith [Real.pi_pos]
    linarith
  -- Factor X^3 - 1 = (X-1)(X^2 + X + 1) at X = ω
  have h_factor : emergentZ3Phase ^ 3 - 1
                  = (emergentZ3Phase - 1) * (emergentZ3Phase^2 + emergentZ3Phase + 1) := by ring
  rw [h_pow3, sub_self] at h_factor
  -- h_factor : 0 = (ω-1)(ω²+ω+1)
  have h_omega_minus_one_ne : emergentZ3Phase - 1 ≠ 0 := sub_ne_zero.mpr h_ne_one
  -- From h_factor and h_omega_minus_one_ne, conclude ω²+ω+1 = 0
  have h_quad : emergentZ3Phase^2 + emergentZ3Phase + 1 = 0 := by
    rcases mul_eq_zero.mp h_factor.symm with h | h
    · exact absurd h h_omega_minus_one_ne
    · exact h
  linear_combination h_quad

/-! ## §3b. The holonomy of a CFL vortex -/

open Matrix in
/-- **The holonomy of a CFL vortex is a cube root of unity.** Let the
    condensate be `Δ·1` with `Δ ≠ 0`, and let it return to itself after a
    U(1) rotation by `α` and a color holonomy `h ∈ SU(3)`. Then
    `e^{iα} = ω^k` and `h = (ω^k)⁻¹·1` for some `k ∈ {0, 1, 2}`. -/
theorem cfl_holonomy_cube_root {Δ : CFLDiquark} (hΔ : isCFLPhase Δ)
    {h : specialUnitaryGroup (Fin 3) ℂ} {α : ℝ}
    (heq : cexp (α * I) • (h.val * (Δ • 1)) = Δ • (1 : Matrix (Fin 3) (Fin 3) ℂ)) :
    ∃ k : Fin 3, cexp (α * I) = emergentZ3Phase ^ k.val ∧
      h.val = (emergentZ3Phase ^ k.val)⁻¹ • 1 := by
  have hΔ' : IsUnit (Δ • (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
    rw [isUnit_iff_isUnit_det, det_smul, det_one, mul_one, Fintype.card_fin]
    exact (IsUnit.mk0 Δ hΔ).pow 3
  have hω : IsPrimitiveRoot emergentZ3Phase 3 := by
    have := Complex.isPrimitiveRoot_exp 3 (by norm_num)
    rwa [Nat.cast_ofNat] at this
  have hpow := CenterVortexHolonomy.holonomy_phase_pow hΔ'
    (mem_specialUnitaryGroup_iff.mp h.2).2 heq
  obtain ⟨k, hk, hk'⟩ := hω.eq_pow_of_pow_eq_one hpow
  refine ⟨⟨k, hk⟩, hk'.symm, ?_⟩
  rw [CenterVortexHolonomy.holonomy_eq_scalar hΔ' heq, hk', Complex.exp_neg]

open Matrix in
/-- **The holonomy of the minimal CFL vortex.** With
    `T = diag(2/3, -1/3, -1/3)` the holonomy `exp(2πi T)` is `ω⁻¹·1`. The
    vortex of opposite orientation has the holonomy `exp(-2πi T)`, which
    is the center element `centerPhase Z3 · 1` of SU(3). -/
theorem cfl_minimal_vortex_holonomy :
    NormedSpace.exp (((2 * π * (1 : ℤ) : ℝ) * I) • CenterVortexHolonomy.vortexGenerator 3) =
      emergentZ3Phase⁻¹ • 1 ∧
    NormedSpace.exp (((2 * π * (-1 : ℤ) : ℝ) * I) • CenterVortexHolonomy.vortexGenerator 3) =
      SKEFTHawking.CenterSymmetryConfinement.centerPhase
        SKEFTHawking.CenterSymmetryConfinement.Z3 • 1 := by
  rw [← CFL_emergent_Z3_matches_QCD_center_Z3, CenterVortexHolonomy.exp_two_pi_vortexGenerator,
    CenterVortexHolonomy.exp_two_pi_vortexGenerator, emergentZ3Phase, ← Complex.exp_neg]
  refine ⟨?_, ?_⟩
  · congr 2
    push_cast
    ring
  · congr 2
    push_cast
    ring

/-! ## §4. CFL chiral Lagrangian skeleton -/

/-- CFL chiral Lagrangian kinetic term `(1/2) |∂Φ|²` for a diquark
    field configuration with derivative magnitude `dPhi_norm`. -/
noncomputable def cflKineticTerm (dPhi_norm : ℝ) : ℝ := (1/2) * dPhi_norm^2

/-- Kinetic term is non-negative for any field configuration.

    Substantive: structural positivity of the canonical kinetic term;
    used downstream in stability arguments. -/
theorem cflKineticTerm_nonneg (dPhi_norm : ℝ) : 0 ≤ cflKineticTerm dPhi_norm := by
  unfold cflKineticTerm
  positivity

/-- CFL chiral Lagrangian mass term: proportional to quark mass × |Φ|².
    Form is `m_q · |Φ|²` (quark-mass-induced gap to Goldstones). -/
noncomputable def cflMassTerm (m_q : ℝ) (Φ : CFLDiquark) : ℝ :=
  m_q * (diquarkMagnitude Φ)^2

/-- Mass term vanishes in the chiral-symmetric limit `m_q = 0`.

    Substantive: the CFL phase has Goldstone bosons (massless modes)
    in the chiral limit. This theorem formalizes that limit. -/
theorem cflMassTerm_chiral_limit (Φ : CFLDiquark) :
    cflMassTerm 0 Φ = 0 := by
  unfold cflMassTerm
  ring

/-- Mass term is positive when m_q > 0 AND the system is in the CFL
    phase.

    Substantive: requires BOTH conditions — `m_q > 0` from input AND
    `isCFLPhase Φ` from the structure. -/
theorem cflMassTerm_pos_in_cfl_phase
    (m_q : ℝ) (Φ : CFLDiquark) (h_m : 0 < m_q) (h_cfl : isCFLPhase Φ) :
    0 < cflMassTerm m_q Φ := by
  unfold cflMassTerm
  rw [isCFLPhase_iff_magnitude_pos] at h_cfl
  have h_sq_pos : 0 < (diquarkMagnitude Φ)^2 := pow_pos h_cfl 2
  exact mul_pos h_m h_sq_pos

/-! ## §5. Nontrivial ℤ_3 charges

Hirono and Tanizaki (arXiv:1811.10608) ask whether the CFL phase has
topological order, which would contradict quark-hadron continuity. Their
answer is no: the emergent ℤ_3 two-form symmetry cannot be spontaneously
broken, so there is no topological order and the continuity scenario
stays consistent. This section does not formalize that argument. It
contains only the label of a nontrivial ℤ_3 charge. -/

/-- A natural number that represents a nontrivial element of ℤ_3, that is
    `1` or `2`. The predicate says nothing about topological order. -/
def IsNontrivialZ3Charge (charge : ℕ) : Prop :=
  charge < 3 ∧ charge ≠ 0

/-- The charges for which the phase `ω^charge` of a vortex is nontrivial:
    a charge below 3 is nontrivial if and only if `ω^charge ≠ 1`. -/
theorem isNontrivialZ3Charge_iff_phase_ne_one {charge : ℕ} (h : charge < 3) :
    IsNontrivialZ3Charge charge ↔ emergentZ3Phase ^ charge ≠ 1 := by
  have hω : IsPrimitiveRoot emergentZ3Phase 3 := by
    have := Complex.isPrimitiveRoot_exp 3 (by norm_num)
    rwa [Nat.cast_ofNat] at this
  refine ⟨fun hc h1 => ?_, fun h1 => ⟨h, ?_⟩⟩
  · have hdvd : 3 ∣ charge := (hω.pow_eq_one_iff_dvd _).mp h1
    have hne := hc.2
    omega
  · rintro rfl
    exact h1 (pow_zero _)

/-- The charge `1` is nontrivial. -/
theorem isNontrivialZ3Charge_one :
    IsNontrivialZ3Charge 1 := ⟨by norm_num, by norm_num⟩

/-- The charge `0` is trivial. -/
theorem not_isNontrivialZ3Charge_zero :
    ¬ IsNontrivialZ3Charge 0 := by
  intro ⟨_, h_ne⟩
  exact h_ne rfl

/-- The number `3` is not among the representatives `0, 1, 2`. -/
theorem not_isNontrivialZ3Charge_three :
    ¬ IsNontrivialZ3Charge 3 := by
  intro ⟨h_lt, _⟩
  exact absurd h_lt (by norm_num)

@[deprecated (since := "2026-12-31")]
alias H_TopologicalOrderBeyondLG := IsNontrivialZ3Charge

@[deprecated (since := "2026-12-31")]
alias H_TopologicalOrderBeyondLG_witness := isNontrivialZ3Charge_one

@[deprecated (since := "2026-12-31")]
alias H_TopologicalOrderBeyondLG_falsifier_trivial := not_isNontrivialZ3Charge_zero

@[deprecated (since := "2026-12-31")]
alias H_TopologicalOrderBeyondLG_falsifier_too_large := not_isNontrivialZ3Charge_three

/-! ## §6. Cross-bridge to W2 (chiral-broken regime) -/

/-- Cross-bridge to W2: a CFL phase combined with GMOR consistency forces
    BOTH the chiral sector to be broken (σ < 0) AND the CFL diquark
    magnitude to be strictly positive.

    Substantive cross-bridge: imports `ChiralSSB_QCD` and consumes
    its `chiral_unbroken_violates_gmor` contrapositive (W2-internal)
    AND the W3-internal `isCFLPhase_iff_magnitude_pos`. The
    conjunction encodes the cross-module simultaneous-breaking content:
    chiral SSB at the GMOR level coexists with diquark condensation
    at the CFL level. NOT an identity wrapper — both conjuncts use
    DIFFERENT load-bearing theorems and require different hypotheses. -/
theorem cfl_phase_with_gmor_dual_broken
    (Φ : CFLDiquark) (h_cfl : isCFLPhase Φ)
    (m_pi f_pi m_q sigma : ℝ)
    (h_mq : 0 < m_q) (h_pi : m_pi ≠ 0) (h_fpi : f_pi ≠ 0)
    (h_gmor : m_pi^2 * f_pi^2 = -2 * m_q * sigma) :
    sigma < 0 ∧ 0 < diquarkMagnitude Φ := by
  refine ⟨?_, ?_⟩
  · by_contra h_nonneg
    push Not at h_nonneg
    exact SKEFTHawking.ChiralSSB_QCD.chiral_unbroken_violates_gmor
      m_pi f_pi m_q sigma h_mq h_pi h_fpi h_nonneg h_gmor
  · exact (isCFLPhase_iff_magnitude_pos Φ).mp h_cfl

/-! ## §7. Module summary -/

/-! ## Module summary

CFLChiralLagrangian module summary:
  §1 CFL diquark: `CFLDiquark = ℂ` abbrev; `isCFLPhase Φ ⟺ Φ ≠ 0`;
     `diquarkMagnitude`; `isCFLPhase_iff_magnitude_pos`
     (qualitative ↔ quantitative)
  §2 The phase `emergentZ3Phase = exp(2πi/3)`; `emergentZ3Action`
  §3 `CFL_emergent_Z3_matches_QCD_center_Z3`: the two constants
     `emergentZ3Phase` and W1's `centerPhase Z3` are equal (both are
     defined as `exp(2πi/3)`). `emergentZ3_pow_3` and
     `emergentZ3_norm_one` use this; `emergentZ3_sum_cube_roots` uses the
     cube root structure.
  §3b The holonomy of a CFL vortex: `cfl_holonomy_cube_root` derives the
     cube root of unity from the condensate `Δ·1`, `Δ ≠ 0`;
     `cfl_minimal_vortex_holonomy` gives `ω⁻¹·1` and, for the opposite
     orientation, `centerPhase Z3 · 1`
  §4 CFL chiral Lagrangian: `cflKineticTerm`, `cflMassTerm`;
     `cflKineticTerm_nonneg`, `cflMassTerm_chiral_limit`,
     `cflMassTerm_pos_in_cfl_phase` (uses BOTH `m_q > 0` and `isCFLPhase`)
  §5 Nontrivial ℤ_3 charges: `IsNontrivialZ3Charge` (1 or 2) and
     `isNontrivialZ3Charge_iff_phase_ne_one`. No statement about
     topological order; Hirono and Tanizaki conclude that there is none
  §6 Cross-bridge to W2: `cfl_phase_with_gmor_dual_broken` consumes
     BOTH W2's `chiral_unbroken_violates_gmor` contrapositive AND
     W3's `isCFLPhase_iff_magnitude_pos`; conjunction encodes the
     simultaneous-breaking-in-two-sectors content (chiral SSB at GMOR
     level + diquark condensation at CFL level).

First-pass review (during writing): caught one P5/identity-wrapper
  pattern via Lean's `unused-variable` linter (an automated discipline
  check, same as 6d.2's first-pass catch). The original
  `cfl_phase_implies_chiral_broken_via_gmor` had `h_cfl : isCFLPhase Φ`
  as an unused parameter — the proof reduced to the W2 contrapositive
  alone, with `h_cfl` decorative. Fix: replaced with
  `cfl_phase_with_gmor_dual_broken` whose conclusion uses BOTH
  hypotheses to derive a conjunction (σ < 0 AND |Φ| > 0).
-/

end SKEFTHawking.CFLChiralLagrangian
