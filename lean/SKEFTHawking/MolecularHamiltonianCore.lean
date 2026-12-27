import SKEFTHawking.CoulombRelativeBound
import SKEFTHawking.SymmetrySectorSelfAdjoint
import SKEFTHawking.KatoRellichLowerBound
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Physlib.QuantumMechanics.Operators.SpectralTheory.KatoRellich

/-!
# The molecular Hamiltonian on its Schwartz core

`molecularHamiltonian_essSelfAdjoint` (in `CoulombRelativeBound`) is a statement about
`kineticOperator.closure + potentialOperator`. This module states the result for PhysLib's own
`SpaceDQuantumSystem.hamiltonianOperator = kineticOperator + potentialOperator`, whose domain is
the kinetic domain intersected with the domain of the Coulomb multiplication operator. That
intersection is the whole Schwartz space (`molecularHamiltonian_domain`).

## Inputs (proved elsewhere)

* `coulomb_isRelBounded_core`: the Coulomb potential is relatively bounded by the kinetic
  operator on the Schwartz core with relative bound below one.
* `kineticOperator_isSelfAdjoint_closure`: the kinetic operator is essentially self-adjoint.
* PhysLib `LinearPMap.IsEssentiallySelfAdjoint.add_of_relBound`: Kato–Rellich for an
  essentially self-adjoint operator and a symmetric relatively bounded perturbation.
* PhysLib `potentialOperator_isSelfAdjoint` with `molecularCoulombPotential_measurable`: the
  Coulomb multiplication operator is self-adjoint on its maximal domain.
* `molecularHamiltonian_essSelfAdjoint` and `coulomb_isRelBounded`: self-adjointness of
  `kineticOperator.closure + potentialOperator` and the relative bound for the closed kinetic
  operator (used for the closure and its domain).
* PhysLib `IsEssentiallySelfAdjoint.unique_self_adjoint_extension`.

## Conventions

The kinetic operator is PhysLib's `(2m)⁻¹ • ∑ pᵢ²` with `pᵢ = -iℏ∂ᵢ`, that is `-(ℏ²/2m)Δ` with
PhysLib's `ℏ`, and the Coulomb couplings are one. The statements hold for every `m > 0`.

## Derived here

* `molecularHamiltonian_domain`: the domain of `hamiltonianOperator` is the Schwartz space.
* `molecularHamiltonian_isEssentiallySelfAdjoint`: `hamiltonianOperator` is essentially
  self-adjoint.
* `molecularHamiltonian_isEssentiallySelfAdjoint_compactSupport`: the compactly supported smooth
  functions are a core (Mathlib `SchwartzMap.dense_hasCompactSupport`).
* `molecularHamiltonian_closure_eq`: its closure is `kineticOperator.closure + potentialOperator`.
* `molecularHamiltonian_lowerBound_of_relBound`, `molecularHamiltonian_bddBelow`: the closure
  is bounded below by `-b / (1 - a)` in terms of the relative-bound constants, using
  `LinearPMap.lowerBound_add_of_relBound` (adapted from hyllios/lean_dft, see
  `KatoRellichLowerBound`).
* `molecularHamiltonian_closure_domain`: the closure has the domain of the closed kinetic
  operator. The identification of that domain with the Sobolev space `H²` is not proved here.
-/

namespace SKEFTHawking.DFT
open QuantumMechanics LinearPMap

section Abstract
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- PhysLib's Kato–Rellich theorem in terms of `IsRelBounded`. -/
lemma isEssentiallySelfAdjoint_add_of_isRelBounded {A B : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A.closure) (hB : IsSelfAdjoint B) {a b : ℝ} (ha : a < 1)
    (hrel : IsRelBounded A B a b) : (A + B).IsEssentiallySelfAdjoint :=
  IsEssentiallySelfAdjoint.add_of_relBound (A := A) (B := B) hA (LinearPMap.IsSelfAdjoint.isSymmetric hB)
    hrel.domain_le ha (fun x hx => hrel.bound ⟨x, hx⟩)

omit [CompleteSpace H] in
/-- Adding a fixed operator preserves extension. -/
lemma add_le_add_right_of_le {A A' B : H →ₗ.[ℂ] H} (h : A ≤ A') : A + B ≤ A' + B := by
  refine ⟨inf_le_inf_right _ h.1, fun x y hxy => ?_⟩
  rw [LinearPMap.add_apply, LinearPMap.add_apply]
  congr 1
  · exact h.2 hxy
  · exact congrArg B (Subtype.ext hxy)

/-- Kato–Rellich with the domain: the closure of `A + B` is `A.closure + B`, whose domain is
that of `A.closure`. -/
lemma closure_add_eq_of_isRelBounded {A B : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A.closure) (hB : IsSelfAdjoint B) {a b : ℝ} (ha : a < 1)
    (hrel : IsRelBounded A B a b) (hsum : IsSelfAdjoint (A.closure + B)) :
    (A + B).closure = A.closure + B :=
  ((isEssentiallySelfAdjoint_add_of_isRelBounded hA hB ha hrel).unique_self_adjoint_extension
    (add_le_add_right_of_le A.le_closure) hsum).symm
end Abstract

/-- The domain of the molecular Hamiltonian is the Schwartz space: every Schwartz function lies in
the domain of the Coulomb multiplication operator. -/
theorem molecularHamiltonian_domain (N : ℕ) (m : ℝ) (hm : 0 < m)
    (nuclei : Finset (Space 3 × ℝ)) :
    (molecularSystem N m hm nuclei).hamiltonianOperator.domain
      = SpaceDHilbertSpace.SchwartzSubmodule (3 * N) := by
  obtain ⟨a, b, -, -, -, hcore⟩ := coulomb_isRelBounded_core m hm nuclei
  have hk : (molecularSystem N m hm nuclei).kineticOperator.domain
      = SpaceDHilbertSpace.SchwartzSubmodule (3 * N) := momentumSqOperator_domain_eq
  show (molecularSystem N m hm nuclei).kineticOperator.domain
      ⊓ (molecularSystem N m hm nuclei).potentialOperator.domain = _
  rw [inf_of_le_left hcore.domain_le, hk]

/-- **The molecular Hamiltonian is essentially self-adjoint on its Schwartz core.** The operator
is PhysLib's `hamiltonianOperator` of `molecularSystem`: kinetic plus Coulomb, with domain the
Schwartz space (`molecularHamiltonian_domain`). -/
theorem molecularHamiltonian_isEssentiallySelfAdjoint (N : ℕ) (m : ℝ) (hm : 0 < m)
    (nuclei : Finset (Space 3 × ℝ)) :
    (molecularSystem N m hm nuclei).hamiltonianOperator.IsEssentiallySelfAdjoint := by
  obtain ⟨a, b, -, ha1, -, hcore⟩ := coulomb_isRelBounded_core m hm nuclei
  exact isEssentiallySelfAdjoint_add_of_isRelBounded
    (kineticOperator_isSelfAdjoint_closure N m hm nuclei)
    ((molecularSystem N m hm nuclei).potentialOperator_isSelfAdjoint
      (molecularCoulombPotential_measurable nuclei).aestronglyMeasurable) ha1 hcore

/-- The closure of the molecular Hamiltonian is the closed kinetic operator plus the Coulomb
multiplication operator. -/
theorem molecularHamiltonian_closure_eq (N : ℕ) (m : ℝ) (hm : 0 < m)
    (nuclei : Finset (Space 3 × ℝ)) :
    (molecularSystem N m hm nuclei).hamiltonianOperator.closure
      = (molecularSystem N m hm nuclei).kineticOperator.closure
        + (molecularSystem N m hm nuclei).potentialOperator := by
  obtain ⟨a, b, -, ha1, -, hcore⟩ := coulomb_isRelBounded_core m hm nuclei
  exact closure_add_eq_of_isRelBounded
    (kineticOperator_isSelfAdjoint_closure N m hm nuclei)
    ((molecularSystem N m hm nuclei).potentialOperator_isSelfAdjoint
      (molecularCoulombPotential_measurable nuclei).aestronglyMeasurable) ha1 hcore
    (molecularHamiltonian_essSelfAdjoint N m hm nuclei)

/-- **Domain.** The self-adjoint molecular Hamiltonian has the domain of the closed kinetic
operator. -/
theorem molecularHamiltonian_closure_domain (N : ℕ) (m : ℝ) (hm : 0 < m)
    (nuclei : Finset (Space 3 × ℝ)) :
    (molecularSystem N m hm nuclei).hamiltonianOperator.closure.domain
      = (molecularSystem N m hm nuclei).kineticOperator.closure.domain := by
  obtain ⟨a, b, -, -, -, hrel⟩ := coulomb_isRelBounded m hm nuclei
  rw [molecularHamiltonian_closure_eq, LinearPMap.add_domain]
  exact inf_of_le_left hrel.domain_le

/-! ### Compactly supported smooth functions as a core -/

open SpaceDHilbertSpace MeasureTheory in
/-- The classes in `L²(Space d)` of compactly supported Schwartz functions, that is of
compactly supported smooth functions. -/
noncomputable def compactSchwartzSubmodule (d : ℕ) : Submodule ℂ (SpaceDHilbertSpace d) :=
  Submodule.map (schwartzIncl volume).toLinearMap
    { carrier := {g : SchwartzMap (Space d) ℂ | HasCompactSupport (g : Space d → ℂ)}
      add_mem' := fun ha hb => ha.add hb
      zero_mem' := HasCompactSupport.zero
      smul_mem' := fun c _ hg => hg.smul_left (f := fun _ => c) }

open SpaceDHilbertSpace MeasureTheory in
/-- **Compactly supported smooth functions form a core.** The molecular Hamiltonian restricted
to the compactly supported smooth functions is essentially self-adjoint. -/
theorem molecularHamiltonian_isEssentiallySelfAdjoint_compactSupport (N : ℕ) (m : ℝ)
    (hm : 0 < m) (nuclei : Finset (Space 3 × ℝ)) :
    ((molecularSystem N m hm nuclei).hamiltonianOperator.domRestrict
      (compactSchwartzSubmodule (3 * N))).IsEssentiallySelfAdjoint := by
  obtain ⟨a, b, ha0, -, hb0, hcore⟩ := coulomb_isRelBounded_core m hm nuclei
  set Q := molecularSystem N m hm nuclei with hQ
  refine isEssentiallySelfAdjoint_domRestrict
    (molecularHamiltonian_isEssentiallySelfAdjoint N m hm nuclei) _ ?_
  rintro ⟨x, hxk, hxp⟩ ε hε
  obtain ⟨f, rfl⟩ := momentumSqOperator_domain_eq (d := 3 * N) ▸ hxk
  set c : ℝ := ‖(Complex.ofReal (2 * Q.m)⁻¹ : ℂ)‖ with hc
  have hc0 : 0 ≤ c := norm_nonneg _
  set δ : ℝ := ε / ((1 + a) * c + b + 1) with hδ
  have hden : 0 < (1 + a) * c + b + 1 := by positivity
  have hδ0 : 0 < δ := by positivity
  let F : SchwartzMap (Space (3 * N)) ℂ → SpaceDHilbertSpace (3 * N) := fun g =>
    schwartzIncl volume (∑ i, QuantumMechanics.momentumCLM i (QuantumMechanics.momentumCLM i g))
  have hF : Continuous F := by fun_prop
  have hI : Continuous fun g : SchwartzMap (Space (3 * N)) ℂ => schwartzIncl volume g :=
    (schwartzIncl volume).continuous
  have hU : IsOpen {g : SchwartzMap (Space (3 * N)) ℂ |
      ‖schwartzIncl volume g - schwartzIncl volume f‖ < δ ∧ ‖F g - F f‖ < δ} :=
    (isOpen_lt (hI.sub continuous_const).norm continuous_const).inter
      (isOpen_lt (hF.sub continuous_const).norm continuous_const)
  obtain ⟨g, ⟨hg1, hg2⟩, hgc⟩ := (SchwartzMap.dense_hasCompactSupport
    (E := Space (3 * N)) (F := ℂ)).inter_open_nonempty _ hU ⟨f, by simp [hδ0]⟩
  have hgk : schwartzIncl volume g ∈ Q.kineticOperator.domain :=
    (momentumSqOperator_domain_eq (d := 3 * N)).symm ▸ ⟨g, rfl⟩
  have hgp := hcore.domain_le hgk
  have hδden : δ * ((1 + a) * c + b + 1) = ε := div_mul_cancel₀ _ hden.ne'
  have hδε : δ ≤ ε := by nlinarith [mul_nonneg ha0 hc0]
  refine ⟨⟨schwartzIncl volume g, hgk, hgp⟩, ⟨g, hgc, rfl⟩, hg1.trans_le hδε, ?_⟩
  -- the difference as an element of the kinetic domain
  set z : Q.kineticOperator.domain := ⟨schwartzIncl volume g, hgk⟩ - ⟨schwartzIncl volume f, hxk⟩
    with hz
  have hkin : ∀ (h : SchwartzMap (Space (3 * N)) ℂ) (hh : schwartzIncl volume h ∈ Q.kineticOperator.domain),
      Q.kineticOperator ⟨schwartzIncl volume h, hh⟩ = (Complex.ofReal (2 * Q.m)⁻¹ : ℂ) • F h := by
    intro h hh
    have := momentumSqOperator_apply_eq h
      (by rw [SchwartzSubmodule.schwartzEquiv_apply_coe]; exact hh)
    simp only [SchwartzSubmodule.schwartzEquiv_apply_coe] at this
    show (Complex.ofReal (2 * Q.m)⁻¹ : ℂ) • QuantumMechanics.momentumSqOperator ⟨_, hh⟩ = _
    rw [this]
  have hkz : ‖Q.kineticOperator z‖ ≤ c * δ := by
    rw [hz, LinearPMap.map_sub, hkin g hgk, hkin f hxk, ← smul_sub, norm_smul]
    exact mul_le_mul_of_nonneg_left hg2.le hc0
  have hzn : ‖(z : SpaceDHilbertSpace (3 * N))‖ ≤ δ := hg1.le
  have hpz := hcore.bound z
  have hsplit : Q.hamiltonianOperator ⟨schwartzIncl volume g, hgk, hgp⟩
      - Q.hamiltonianOperator ⟨schwartzIncl volume f, hxk, hxp⟩
      = Q.kineticOperator z + Q.potentialOperator ⟨(z : SpaceDHilbertSpace (3 * N)),
          hcore.domain_le z.2⟩ := by
    have e1 : Q.hamiltonianOperator ⟨schwartzIncl volume g, hgk, hgp⟩
        = Q.kineticOperator ⟨_, hgk⟩ + Q.potentialOperator ⟨_, hgp⟩ := rfl
    have e2 : Q.hamiltonianOperator ⟨schwartzIncl volume f, hxk, hxp⟩
        = Q.kineticOperator ⟨_, hxk⟩ + Q.potentialOperator ⟨_, hxp⟩ := rfl
    have e3 : (⟨(z : SpaceDHilbertSpace (3 * N)), hcore.domain_le z.2⟩ : Q.potentialOperator.domain)
        = ⟨_, hgp⟩ - ⟨_, hxp⟩ := rfl
    rw [e1, e2, e3, hz, LinearPMap.map_sub, LinearPMap.map_sub]
    exact add_sub_add_comm _ _ _ _
  show ‖Q.hamiltonianOperator ⟨schwartzIncl volume g, hgk, hgp⟩
      - Q.hamiltonianOperator ⟨schwartzIncl volume f, hxk, hxp⟩‖ < ε
  rw [hsplit]
  calc ‖Q.kineticOperator z + Q.potentialOperator ⟨(z : SpaceDHilbertSpace (3 * N)), _⟩‖
      ≤ ‖Q.kineticOperator z‖ + (a * ‖Q.kineticOperator z‖ + b * ‖(z : SpaceDHilbertSpace (3 * N))‖) :=
        (norm_add_le _ _).trans (by gcongr)
    _ ≤ c * δ + (a * (c * δ) + b * δ) := by gcongr
    _ = ((1 + a) * c + b) * δ := by ring
    _ < ε := by nlinarith

/-! ### Lower bound -/

open SpaceDHilbertSpace MeasureTheory InnerProductSpace in
/-- The kinetic operator is nonnegative on the Schwartz core: `⟪∑ pᵢ² ψ, ψ⟫ = ∑ ‖pᵢ ψ‖²`. -/
lemma momentumSqOperator_re_inner_nonneg {d : ℕ} (ψ : (momentumSqOperator (d := d)).domain) :
    0 ≤ (inner ℂ (momentumSqOperator ψ) (ψ : SpaceDHilbertSpace d)).re := by
  obtain ⟨ψ, hψ⟩ := ψ
  obtain ⟨f, rfl⟩ := momentumSqOperator_domain_eq (d := d) ▸ hψ
  have e1 := momentumSqOperator_apply_eq f
    (by rw [SchwartzSubmodule.schwartzEquiv_apply_coe]; exact hψ)
  simp only [SchwartzSubmodule.schwartzEquiv_apply_coe] at e1
  show 0 ≤ (inner ℂ (momentumSqOperator ⟨schwartzIncl volume f, hψ⟩) (schwartzIncl volume f)).re
  rw [e1, map_sum, sum_inner (𝕜 := ℂ), Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have hsym := momentumOperator_isSymmetric (d := d) i
    (schwartzEquiv volume (momentumCLM i f)) (schwartzEquiv volume f)
  simp only [momentumOperator_apply, LinearEquiv.symm_apply_apply,
    SchwartzSubmodule.schwartzEquiv_apply_coe] at hsym
  rw [hsym]
  exact inner_self_nonneg (𝕜 := ℂ)

/-- Nonnegativity passes from a closable operator to its closure. -/
lemma closure_re_inner_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →ₗ.[ℂ] H} (hT : T.IsClosable)
    (h : ∀ x : T.domain, 0 ≤ (inner ℂ (T x) (x : H)).re) (x : T.closure.domain) :
    0 ≤ (inner ℂ (T.closure x) (x : H)).re := by
  have hx : ((x : H), T.closure x) ∈ closure (T.graph : Set (H × H)) := by
    have : ((x : H), T.closure x) ∈ T.graph.topologicalClosure := by
      rw [hT.graph_closure_eq_closure_graph]; exact T.closure.mem_graph x
    exact this
  have hcl : IsClosed {q : H × H | 0 ≤ (inner ℂ q.2 q.1).re} :=
    isClosed_le continuous_const (by fun_prop)
  have hsub : (T.graph : Set (H × H)) ⊆ {q : H × H | 0 ≤ (inner ℂ q.2 q.1).re} := by
    rintro ⟨u, v⟩ huv
    obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff T).mp huv
    simp only at hy1 hy2
    subst hy1 hy2
    exact h y
  exact closure_minimal hsub hcl hx

/-- The Kato–Rellich lower bound for an operator `S` equal to `A.closure + B`. The caller
supplies the identification of `S`. -/
lemma lowerBound_closure_of_relBound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A B S : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A.closure) (hB : B.IsSymmetric)
    (hpos : ∀ x : A.closure.domain, 0 ≤ (inner ℂ (A.closure x) (x : H)).re)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b) (hrel : IsRelBounded A.closure B a b)
    (hS : S = A.closure + B) (ψ : S.domain) :
    -(b / (1 - a)) * ‖(ψ : H)‖ ^ 2 ≤ (inner ℂ (S ψ) (ψ : H)).re := by
  subst hS
  exact LinearPMap.lowerBound_add_of_relBound hA hB hrel.domain_le hpos ha0 ha1 hb0 hrel.bound ψ

/-- A nonnegative real multiple of a nonnegative operator is nonnegative. -/
lemma smul_re_inner_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →ₗ.[ℂ] H} (h : ∀ x : T.domain, 0 ≤ (inner ℂ (T x) (x : H)).re) {c : ℝ} (hc : 0 ≤ c)
    (x : ((c : ℂ) • T).domain) : 0 ≤ (inner ℂ (((c : ℂ) • T) x) (x : H)).re := by
  rw [LinearPMap.smul_apply, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
  exact mul_nonneg hc (h x)

/-- **Lower bound, explicit in the relative-bound constants.** If the Coulomb potential is
relatively bounded by the closed kinetic operator with constants `a < 1` and `b`, the
self-adjoint molecular Hamiltonian satisfies `re ⟪H ψ, ψ⟫ ≥ -(b / (1 - a)) ‖ψ‖²`. -/
theorem molecularHamiltonian_lowerBound_of_relBound (N : ℕ) (m : ℝ) (hm : 0 < m)
    (nuclei : Finset (Space 3 × ℝ)) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b)
    (hrel : IsRelBounded (molecularSystem N m hm nuclei).kineticOperator.closure
      (molecularSystem N m hm nuclei).potentialOperator a b)
    (ψ : (molecularSystem N m hm nuclei).hamiltonianOperator.closure.domain) :
    -(b / (1 - a)) * ‖(ψ : SpaceDHilbertSpace (3 * N))‖ ^ 2
      ≤ (inner ℂ ((molecularSystem N m hm nuclei).hamiltonianOperator.closure ψ)
          (ψ : SpaceDHilbertSpace (3 * N))).re := by
  have hkin := kineticOperator_isSelfAdjoint_closure N m hm nuclei
  have hpos0 : ∀ x : (molecularSystem N m hm nuclei).kineticOperator.domain,
      0 ≤ (inner ℂ ((molecularSystem N m hm nuclei).kineticOperator x)
        (x : SpaceDHilbertSpace (3 * N))).re :=
    smul_re_inner_nonneg (T := momentumSqOperator (d := 3 * N))
      momentumSqOperator_re_inner_nonneg (c := (2 * m)⁻¹) (by positivity)
  have hV : (molecularSystem N m hm nuclei).potentialOperator.IsSymmetric :=
    LinearPMap.IsSelfAdjoint.isSymmetric
      ((molecularSystem N m hm nuclei).potentialOperator_isSelfAdjoint
        (molecularCoulombPotential_measurable nuclei).aestronglyMeasurable)
  exact lowerBound_closure_of_relBound hkin hV
    (closure_re_inner_nonneg (LinearPMap.IsEssentiallySelfAdjoint.isClosable hkin) hpos0)
    ha0 ha1 hb0 hrel (molecularHamiltonian_closure_eq N m hm nuclei) ψ

/-- **The molecular Hamiltonian is bounded below.** -/
theorem molecularHamiltonian_bddBelow (N : ℕ) (m : ℝ) (hm : 0 < m)
    (nuclei : Finset (Space 3 × ℝ)) :
    ∃ c : ℝ, ∀ ψ : (molecularSystem N m hm nuclei).hamiltonianOperator.closure.domain,
      c * ‖(ψ : SpaceDHilbertSpace (3 * N))‖ ^ 2
        ≤ (inner ℂ ((molecularSystem N m hm nuclei).hamiltonianOperator.closure ψ)
            (ψ : SpaceDHilbertSpace (3 * N))).re := by
  obtain ⟨a, b, ha0, ha1, hb0, hrel⟩ := coulomb_isRelBounded m hm nuclei
  exact ⟨-(b / (1 - a)), molecularHamiltonian_lowerBound_of_relBound N m hm nuclei ha0 ha1 hb0 hrel⟩

end SKEFTHawking.DFT
