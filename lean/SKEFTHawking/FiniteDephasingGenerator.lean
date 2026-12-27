import SKEFTHawking.FiniteKMSClasses
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The generator of the reset and dephasing action on a reconstructed space. For sectors
of a faithful state, the action with scalars `exp (-(rate k * t))` is a one-parameter
family whose time derivative is minus the action of the rates: the action of any scalars
is the sum of the scalars times the sector projections of the space. For a dephasing map
the flow at reset rate `γ` and dephasing rate `η` has rates `0`, `γ` and `γ + η` on the
scalar, centered retained and dephased sectors. Its generator is `γ` times the complement
of the scalar projection plus `η` times the complement of the retained projection; it is
symmetric, positive when `γ` and `γ + η` are nonnegative, commutes with the flow, vanishes
on a family of multiples of the identity, and the flow of a slice is the schedule transfer
of that slice. -/

noncomputable section
open Matrix
open scoped ComplexOrder InnerProductSpace

namespace SKEFTHawking.FiniteKMSSectors
open FinitePositiveKernel FiniteKMSGeometry

namespace Sectors
variable {n : Type*} [Fintype n] [DecidableEq n] {S : Root n} {κ : Type*} [Fintype κ]
  [DecidableEq κ] (T : Sectors S κ)
variable {ι : Type*} [Fintype ι] {K : Matrix ι ι ℂ} {M : ι → Matrix n n ℂ}
variable (hK : K.PosSemidef) (hKM : K = S.formKernel M)
variable (hP : ∀ k u, T.P k (M u) ∈ Submodule.span ℂ (Set.range M))

/-- The projection of the reconstructed space onto the classes of one sector. -/
def projection (k : κ) : Space K hK →ₗ[ℂ] Space K hK :=
  T.transfer hK hKM hP (Pi.single k 1)

/-- In coordinates the projection is the sector projection. -/
theorem coordinates_projection (k : κ) (z : Space K hK) :
    S.coordinates hK hKM (T.projection hK hKM hP k z) = T.P k (S.coordinates hK hKM z) := by
  rw [projection, T.coordinates_transfer, T.spectral_apply, Finset.sum_eq_single k]
  · rw [Pi.single_eq_same, one_smul]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- The action of any scalars is the sum of the scalars times the sector projections. -/
theorem transfer_eq_sum (c : κ → ℂ) (z : Space K hK) :
    T.transfer hK hKM hP c z = ∑ k, c k • T.projection hK hKM hP k z := by
  apply S.coordinates_injective hK hKM
  rw [T.coordinates_transfer, T.spectral_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, coordinates_projection]

omit [DecidableEq κ] in
/-- The time derivative of the action with sector scalars `exp (-(rate k * t))` is minus
the action of the rates, for complex rates. -/
theorem hasDerivAt_transfer_cexp (rate : κ → ℂ) (t : ℝ) (z : Space K hK) :
    HasDerivAt
      (fun s : ℝ => T.transfer hK hKM hP (fun k => Complex.exp (-(rate k * s))) z)
      (-(T.transfer hK hKM hP rate
        (T.transfer hK hKM hP (fun k => Complex.exp (-(rate k * t))) z))) t := by
  classical
  have hterm : ∀ k : κ, HasDerivAt
      (fun s : ℝ => Complex.exp (-(rate k * s)) • T.projection hK hKM hP k z)
      ((Complex.exp (-(rate k * t)) * -rate k) • T.projection hK hKM hP k z) t := by
    intro k
    have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    have h1 : HasDerivAt (fun s : ℝ => -(rate k * (s : ℂ))) (-rate k) t := by
      have := (h0.const_mul (rate k)).neg
      rwa [mul_one] at this
    exact h1.cexp.smul_const _
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hterm k
  have hf : (fun s : ℝ => T.transfer hK hKM hP (fun k => Complex.exp (-(rate k * s))) z) =
      fun s : ℝ => ∑ k, Complex.exp (-(rate k * s)) • T.projection hK hKM hP k z :=
    funext fun s => T.transfer_eq_sum hK hKM hP _ z
  rw [hf]
  convert hsum using 1
  rw [← LinearMap.comp_apply, T.transfer_comp, T.transfer_eq_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← neg_smul, Pi.mul_apply]
  ring_nf

omit [DecidableEq κ] in
/-- The time derivative of the action with exponentially decaying sector scalars is minus
the action of the rates. -/
theorem hasDerivAt_transfer_exp (rate : κ → ℝ) (t : ℝ) (z : Space K hK) :
    HasDerivAt
      (fun s : ℝ => T.transfer hK hKM hP (fun k => (Real.exp (-(rate k * s)) : ℂ)) z)
      (-(T.transfer hK hKM hP (fun k => (rate k : ℂ))
        (T.transfer hK hKM hP (fun k => (Real.exp (-(rate k * t)) : ℂ)) z))) t := by
  have h := T.hasDerivAt_transfer_cexp hK hKM hP (fun k => (rate k : ℂ)) t z
  simpa only [Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul] using h

end Sectors

end SKEFTHawking.FiniteKMSSectors

namespace SKEFTHawking.FiniteDephasingSchedule
open FinitePositiveKernel FiniteKMSGeometry FiniteKMSSectors

namespace Dephasing
variable {n : Type*} [Fintype n] [DecidableEq n] {S : Root n} (T : Dephasing S)

/-- With the first scalar one and the second zero the Heisenberg map is the dephasing
map. -/
theorem heisenberg_one_zero (A : Matrix n n ℂ) : T.heisenberg 1 0 A = T.D A := by
  rw [T.heisenberg_apply]
  simp

variable {ι : Type*} [Fintype ι] {K : Matrix ι ι ℂ} {M : ι → Matrix n n ℂ}
variable (hK : K.PosSemidef) (hKM : K = S.formKernel M)
variable (hE : ∀ u, expectation S (M u) ∈ Submodule.span ℂ (Set.range M))
variable (hD : ∀ u, T.D (M u) ∈ Submodule.span ℂ (Set.range M))

/-- The projection onto the classes of the retained observables. -/
def retainedProjection : Space K hK →ₗ[ℂ] Space K hK := T.transfer hK hKM hE hD 1 0

/-- In coordinates the retained projection is the dephasing map. -/
theorem coordinates_retainedProjection (z : Space K hK) :
    S.coordinates hK hKM (T.retainedProjection hK hKM hE hD z) =
      T.D (S.coordinates hK hKM z) := by
  rw [retainedProjection, T.coordinates_transfer, heisenberg_one_zero]

/-- The retained projection is idempotent. -/
theorem retainedProjection_idem (z : Space K hK) :
    T.retainedProjection hK hKM hE hD (T.retainedProjection hK hKM hE hD z) =
      T.retainedProjection hK hKM hE hD z := by
  rw [retainedProjection, T.transfer_comp, mul_one, mul_zero]

/-- The retained projection is symmetric. -/
theorem retainedProjection_isSymmetric : (T.retainedProjection hK hKM hE hD).IsSymmetric :=
  T.transfer_isSymmetric hK hKM hE hD 1 0

/-- The scalar projection is the projection onto the classes of the first sector. -/
theorem scalarProjection_eq_projection :
    T.scalarProjection hK hKM hE hD =
      T.sectors.projection hK hKM (T.sector_mem_span hE hD) 0 := by
  refine LinearMap.ext fun z => S.coordinates_injective hK hKM ?_
  rw [T.coordinates_scalarProjection, Sectors.coordinates_projection]
  rfl

/-- The retained projection is the sum of the projections onto the classes of the first
two sectors. -/
theorem retainedProjection_eq_projection :
    T.retainedProjection hK hKM hE hD =
      T.sectors.projection hK hKM (T.sector_mem_span hE hD) 0 +
        T.sectors.projection hK hKM (T.sector_mem_span hE hD) 1 := by
  refine LinearMap.ext fun z => S.coordinates_injective hK hKM ?_
  rw [coordinates_retainedProjection, LinearMap.add_apply, map_add,
    Sectors.coordinates_projection, Sectors.coordinates_projection]
  simp [sectors, Sectors.ofNested]

/-- The rates of the three sectors at reset rate `γ` and dephasing rate `η`. -/
def rates (γ η : ℝ) : Fin 3 → ℝ := ![0, γ, γ + η]

/-- The generator of the reset and dephasing flow: the action of the sector rates. The
sign is that of a dissipation operator, positive for nonnegative rates, so the flow has
derivative minus the generator; a Lindblad generator in the convention `exp (t L)`
corresponds to minus its trace dual. -/
def generator (γ η : ℝ) : Space K hK →ₗ[ℂ] Space K hK :=
  T.sectors.transfer hK hKM (T.sector_mem_span hE hD) fun k => (rates γ η k : ℂ)

/-- In coordinates the generator removes the expectation at the reset rate and the
dephased part at the dephasing rate. -/
theorem coordinates_generator (γ η : ℝ) (z : Space K hK) :
    S.coordinates hK hKM (T.generator hK hKM hE hD γ η z) =
      (γ : ℂ) • (S.coordinates hK hKM z - expectation S (S.coordinates hK hKM z)) +
        (η : ℂ) • (S.coordinates hK hKM z - T.D (S.coordinates hK hKM z)) := by
  rw [generator, Sectors.coordinates_transfer, Sectors.spectral_apply, Fin.sum_univ_three]
  simp only [sectors, Sectors.ofNested, rates, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, LinearMap.sub_apply,
    LinearMap.id_apply, Complex.ofReal_zero, zero_smul, zero_add, Complex.ofReal_add]
  module

/-- The generator is the reset rate times the complement of the scalar projection plus the
dephasing rate times the complement of the retained projection. -/
theorem generator_apply (γ η : ℝ) (z : Space K hK) :
    T.generator hK hKM hE hD γ η z =
      (γ : ℂ) • (z - T.scalarProjection hK hKM hE hD z) +
        (η : ℂ) • (z - T.retainedProjection hK hKM hE hD z) := by
  apply S.coordinates_injective hK hKM
  rw [coordinates_generator, map_add, map_smul, map_smul, map_sub, map_sub,
    T.coordinates_scalarProjection, coordinates_retainedProjection]

theorem generator_isSymmetric (γ η : ℝ) : (T.generator hK hKM hE hD γ η).IsSymmetric :=
  T.sectors.transfer_isSymmetric hK hKM _ fun _ => Complex.conj_ofReal _

/-- The generator is positive when the reset rate and the sum of the rates are
nonnegative. -/
theorem generator_isPositive {γ η : ℝ} (hγ : 0 ≤ γ) (hγη : 0 ≤ γ + η) :
    (T.generator hK hKM hE hD γ η).IsPositive :=
  T.sectors.transfer_isPositive hK hKM _ fun k => by
    refine Complex.zero_le_real.mpr ?_
    fin_cases k
    · exact le_rfl
    · exact hγ
    · exact hγη

/-- The flow at reset rate `γ` and dephasing rate `η` for time `t`. -/
def flow (γ η t : ℝ) : Space K hK →ₗ[ℂ] Space K hK :=
  T.transfer hK hKM hE hD (Real.exp (-γ * t)) (Real.exp (-(γ + η) * t))

theorem flow_eq (γ η t : ℝ) :
    T.flow hK hKM hE hD γ η t =
      T.sectors.transfer hK hKM (T.sector_mem_span hE hD)
        fun k => (Real.exp (-(rates γ η k * t)) : ℂ) := by
  rw [flow, transfer]
  congr 1
  funext k
  fin_cases k
  · simp [rates]
  · simp [rates]
  · change ((Real.exp (-(γ + η) * t) : ℝ) : ℂ) = ((Real.exp (-((γ + η) * t)) : ℝ) : ℂ)
    rw [neg_mul]

theorem flow_zero (γ η : ℝ) (z : Space K hK) : T.flow hK hKM hE hD γ η 0 z = z := by
  rw [flow, mul_zero, mul_zero, Real.exp_zero, T.transfer_id]

/-- The flow is a one-parameter semigroup. -/
theorem flow_add (γ η s t : ℝ) (z : Space K hK) :
    T.flow hK hKM hE hD γ η (s + t) z =
      T.flow hK hKM hE hD γ η s (T.flow hK hKM hE hD γ η t z) := by
  rw [flow, flow, flow, T.transfer_comp, mul_add, mul_add, Real.exp_add, Real.exp_add]

/-- The generator commutes with every flow. -/
theorem generator_flow (γ η γ' η' t : ℝ) (z : Space K hK) :
    T.generator hK hKM hE hD γ η (T.flow hK hKM hE hD γ' η' t z) =
      T.flow hK hKM hE hD γ' η' t (T.generator hK hKM hE hD γ η z) := by
  rw [flow_eq, generator, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    Sectors.transfer_comp, Sectors.transfer_comp, mul_comm]

/-- The time derivative of an orbit of the flow is minus the generator applied to the
orbit. -/
theorem hasDerivAt_flow (γ η t : ℝ) (z : Space K hK) :
    HasDerivAt (fun s : ℝ => T.flow hK hKM hE hD γ η s z)
      (-(T.generator hK hKM hE hD γ η (T.flow hK hKM hE hD γ η t z))) t := by
  simp only [flow_eq, generator]
  exact T.sectors.hasDerivAt_transfer_exp hK hKM _ (rates γ η) t z

/-- The class of a centered retained observable is an eigenvector of the generator at the
reset rate. -/
theorem generator_of_centered (γ η : ℝ) {z : Space K hK}
    (hd : T.D (S.coordinates hK hKM z) = S.coordinates hK hKM z)
    (he : expectation S (S.coordinates hK hKM z) = 0) :
    T.generator hK hKM hE hD γ η z = (γ : ℂ) • z := by
  apply S.coordinates_injective hK hKM
  rw [coordinates_generator, hd, he, map_smul]
  simp

/-- The class of a dephased observable is an eigenvector of the generator at the sum of
the rates. -/
theorem generator_of_dephased (γ η : ℝ) {z : Space K hK}
    (hd : T.D (S.coordinates hK hKM z) = 0) :
    T.generator hK hKM hE hD γ η z = ((γ + η : ℝ) : ℂ) • z := by
  have he : expectation S (S.coordinates hK hKM z) = 0 := by
    rw [← T.expectation_D, hd, map_zero]
  apply S.coordinates_injective hK hKM
  rw [coordinates_generator, hd, he, map_smul]
  simp [add_smul]

/-- The class of a multiple of the identity is annihilated by the generator. -/
theorem generator_of_scalar (γ η : ℝ) {z : Space K hK}
    (he : expectation S (S.coordinates hK hKM z) = S.coordinates hK hKM z) :
    T.generator hK hKM hE hD γ η z = 0 := by
  apply S.coordinates_injective hK hKM
  rw [coordinates_generator, ← he, T.D_expectation, expectation_idem, map_zero]
  simp

/-- On a family of multiples of the identity the generator vanishes. -/
theorem generator_eq_zero (γ η : ℝ)
    (hM : ∀ u, M u ∈ Submodule.span ℂ {(1 : Matrix n n ℂ)}) (z : Space K hK) :
    T.generator hK hKM hE hD γ η z = 0 :=
  T.generator_of_scalar hK hKM hE hD γ η (by
    rw [← T.coordinates_scalarProjection hK hKM hE hD,
      T.scalarProjection_eq_self hK hKM hE hD hM])

/-- On the fully reset images of any family the generator vanishes. -/
theorem generator_reset (N : ι → Matrix n n ℂ)
    (hKN : K = S.formKernel fun u => expectation S (N u)) (γ η : ℝ) (z : Space K hK) :
    T.generator hK hKN (expectation_expectation_mem_span N)
      (T.D_expectation_mem_span N) γ η z = 0 :=
  T.generator_eq_zero hK hKN _ _ γ η (fun u => expectation_mem_span_one (N u)) z

end Dephasing

section Slice
variable {n : Type*} [Fintype n] [DecidableEq n] {S : Root n} (T : Dephasing S)
variable {ι : Type*} [Fintype ι] {K : Matrix ι ι ℂ} {M : ι → Matrix n n ℂ}
variable (hK : K.PosSemidef) (hKM : K = S.formKernel M)
variable (hE : ∀ u, expectation S (M u) ∈ Submodule.span ℂ (Set.range M))
variable (hD : ∀ u, T.D (M u) ∈ Submodule.span ℂ (Set.range M))

/-- The schedule transfer of one slice is the flow at the slice's rates for its
duration. -/
theorem scheduleTransfer_singleton (h : Slice) :
    scheduleTransfer T hK hKM hE hD [h] = T.flow hK hKM hE hD h.gamma h.eta h.duration := by
  rw [scheduleTransfer, alpha_singleton, beta_singleton, Dephasing.flow]

end Slice

end SKEFTHawking.FiniteDephasingSchedule
