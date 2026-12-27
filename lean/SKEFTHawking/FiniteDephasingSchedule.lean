import SKEFTHawking.FiniteKMSSectors

/-! Reset and dephasing for a faithful state with a compatible dephasing map. A
`Dephasing` is a positive unital idempotent that is its own state map for the state; the
diagonal part for a diagonal faithful state is one. Neither complete positivity nor the bimodule
law of a conditional expectation is assumed. The observables split into three sectors for
the symmetric form: the multiples of the identity, the centered retained observables and
the dephased observables. The map `heisenberg a b` scales the second sector by `a` and the
third by `b`. It composes by multiplying scalars, forms a reversible pair with its state
map, and on the reconstructed space of a family of observables closed under the expectation
and the dephasing map it acts symmetrically, positively for nonnegative scalars and
contractively for scalars of modulus at most one. A schedule is a list of slices with a
reset rate, a dephasing rate and a duration; its scalars are `exp (-G)` and
`exp (-(G + D))` for the accumulated doses, so schedules compose by concatenation and every
schedule kernel is positive semidefinite. -/

noncomputable section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace

namespace SKEFTHawking.FiniteDephasingSchedule
open FinitePositiveKernel FiniteGramReconstruction FiniteKMSGeometry FiniteKMSSectors

section Expectation
variable {n : Type*} [Fintype n] [DecidableEq n] (S : Root n)

/-- The expectation in the state, as a multiple of the identity. -/
def expectation : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ := S.resetHeisenberg 0

theorem expectation_apply (A : Matrix n n ℂ) :
    expectation S A = (S.rho * A).trace • (1 : Matrix n n ℂ) :=
  S.resetHeisenberg_zero A

theorem expectation_idem (A : Matrix n n ℂ) :
    expectation S (expectation S A) = expectation S A := by
  rw [expectation, Root.resetHeisenberg_comp, mul_zero]

theorem expectation_one : expectation S 1 = 1 := S.resetHeisenberg_apply_one 0

theorem expectation_symm (A B : Matrix n n ℂ) :
    S.form (expectation S A) B = S.form A (expectation S B) :=
  (S.resetPair 0).form_symm A B

end Expectation

/-- A dephasing map compatible with the state: a positive unital idempotent that is its
own state map. Complete positivity and the bimodule law are not assumed. -/
structure Dephasing {n : Type*} [Fintype n] [DecidableEq n] (S : Root n) where
  /-- The dephasing map. -/
  D : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ
  /-- The dephasing map is its own state map. -/
  pair : S.ReversiblePair D D
  /-- The dephasing map is idempotent. -/
  idem : ∀ A, D (D A) = D A
  /-- The dephasing map is unital. -/
  map_one : D 1 = 1
  /-- The dephasing map preserves positivity. -/
  posSemidef : ∀ X : Matrix n n ℂ, X.PosSemidef → (D X).PosSemidef

/-- Nonnegative real scalars give nonnegative sector scalars. -/
theorem scalars_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : Fin 3) :
    0 ≤ ![1, (a : ℂ), (b : ℂ)] k := by
  fin_cases k
  · exact zero_le_one
  · exact Complex.zero_le_real.mpr ha
  · exact Complex.zero_le_real.mpr hb

namespace Dephasing
variable {n : Type*} [Fintype n] [DecidableEq n] {S : Root n} (T : Dephasing S)

/-- The dephasing map leaves the state fixed. -/
theorem D_rho : T.D S.rho = S.rho := T.pair.stationary T.map_one

/-- The dephasing map preserves the expectation in the state. -/
theorem trace_rho (A : Matrix n n ℂ) : (S.rho * T.D A).trace = (S.rho * A).trace := by
  rw [T.pair.dual, T.D_rho]

/-- The dephasing map preserves the trace. -/
theorem trace_D (X : Matrix n n ℂ) : (T.D X).trace = X.trace := T.pair.trace_map T.map_one X

theorem expectation_D (A : Matrix n n ℂ) : expectation S (T.D A) = expectation S A := by
  rw [expectation_apply, expectation_apply, T.trace_rho]

theorem D_expectation (A : Matrix n n ℂ) : T.D (expectation S A) = expectation S A := by
  rw [expectation_apply, map_smul, T.map_one]

/-- The scalar, centered retained and dephased sectors. -/
def sectors : Sectors S (Fin 3) :=
  Sectors.ofNested (expectation S) T.D (expectation_symm S) T.pair.form_symm
    (expectation_idem S) T.idem T.expectation_D

/-- The Heisenberg map scaling the centered retained sector by `a` and the dephased sector
by `b`. -/
def heisenberg (a b : ℝ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  T.sectors.spectral ![1, (a : ℂ), (b : ℂ)]

theorem heisenberg_apply (a b : ℝ) (A : Matrix n n ℂ) :
    T.heisenberg a b A =
      expectation S A + (a : ℂ) • (T.D A - expectation S A) + (b : ℂ) • (A - T.D A) := by
  rw [heisenberg, Sectors.spectral_apply, Fin.sum_univ_three]
  simp [sectors, Sectors.ofNested]

theorem heisenberg_eq (a b : ℝ) :
    T.heisenberg a b =
      expectation S + (a : ℂ) • (T.D - expectation S) + (b : ℂ) • (LinearMap.id - T.D) :=
  LinearMap.ext fun A => T.heisenberg_apply a b A

/-- Scalars multiply under composition. -/
theorem heisenberg_comp (a b c d : ℝ) (A : Matrix n n ℂ) :
    T.heisenberg a b (T.heisenberg c d A) = T.heisenberg (a * c) (b * d) A := by
  rw [heisenberg, heisenberg, Sectors.spectral_comp, heisenberg]
  congr 2
  funext k
  fin_cases k <;> simp

theorem heisenberg_id (A : Matrix n n ℂ) : T.heisenberg 1 1 A = A := by
  rw [heisenberg_apply]
  simp

theorem heisenberg_apply_one (a b : ℝ) : T.heisenberg a b 1 = 1 := by
  rw [heisenberg_apply, expectation_one, T.map_one]
  simp

/-- A centered retained observable is scaled by the first scalar. -/
theorem heisenberg_of_centered (a b : ℝ) {A : Matrix n n ℂ} (hd : T.D A = A)
    (he : expectation S A = 0) : T.heisenberg a b A = (a : ℂ) • A := by
  rw [heisenberg_apply, hd, he]
  simp

/-- A dephased observable is scaled by the second scalar. -/
theorem heisenberg_of_dephased (a b : ℝ) {A : Matrix n n ℂ} (hd : T.D A = 0) :
    T.heisenberg a b A = (b : ℂ) • A := by
  have he : expectation S A = 0 := by
    rw [← T.expectation_D, hd, map_zero]
  rw [heisenberg_apply, hd, he]
  simp

/-- With equal scalars the map is the reset mixture toward the state. -/
theorem heisenberg_self (a : ℝ) (A : Matrix n n ℂ) :
    T.heisenberg a a A = S.resetHeisenberg a A := by
  rw [heisenberg_apply, expectation_apply, Root.resetHeisenberg_apply]
  simp only [smul_sub, sub_smul, one_smul]
  abel

/-- The state map dual to `heisenberg`. -/
def state (a b : ℝ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  S.resetState 0 + (a : ℂ) • (T.D - S.resetState 0) + (b : ℂ) • (LinearMap.id - T.D)

theorem state_apply (a b : ℝ) (X : Matrix n n ℂ) :
    T.state a b X =
      X.trace • S.rho + (a : ℂ) • (T.D X - X.trace • S.rho) + (b : ℂ) • (X - T.D X) := by
  simp [state, Root.resetState_apply]

/-- With equal scalars the state map is the reset mixture toward the state. -/
theorem state_self (a : ℝ) (X : Matrix n n ℂ) : T.state a a X = S.resetState a X := by
  rw [state_apply, Root.resetState_apply]
  simp only [smul_sub, sub_smul, one_smul]
  abel

/-- The state map and the Heisenberg map form a reversible pair. -/
theorem reversiblePair (a b : ℝ) : S.ReversiblePair (T.state a b) (T.heisenberg a b) := by
  rw [heisenberg_eq]
  have hE := S.resetPair 0
  exact (hE.add ((T.pair.sub hE).real_smul a)).add
    ((Root.ReversiblePair.id.sub T.pair).real_smul b)

theorem state_apply_rho (a b : ℝ) : T.state a b S.rho = S.rho :=
  (T.reversiblePair a b).stationary (T.heisenberg_apply_one a b)

theorem state_trace (a b : ℝ) (X : Matrix n n ℂ) : (T.state a b X).trace = X.trace :=
  (T.reversiblePair a b).trace_map (T.heisenberg_apply_one a b) X

/-- The state maps compose by multiplying their scalars. -/
theorem state_comp (a b c d : ℝ) (X : Matrix n n ℂ) :
    T.state a b (T.state c d X) = T.state (a * c) (b * d) X := by
  refine Matrix.ext_iff_trace_mul_left.mpr fun A => ?_
  rw [(T.reversiblePair a b).dual, (T.reversiblePair c d).dual, heisenberg_comp,
    (T.reversiblePair (a * c) (b * d)).dual, mul_comm c a, mul_comm d b]

/-- The state map as a combination of full reset, the dephasing map and the identity. The
coefficients are nonnegative for `0 ≤ b ≤ a ≤ 1`. -/
theorem state_convex (a b : ℝ) (X : Matrix n n ℂ) :
    T.state a b X =
      (1 - (a : ℂ)) • (X.trace • S.rho) + ((a : ℂ) - (b : ℂ)) • T.D X + (b : ℂ) • X := by
  rw [state_apply]
  module

/-- On a traceless matrix the reset part of the state map drops out. -/
theorem state_of_trace_eq_zero (a b : ℝ) {W : Matrix n n ℂ} (hW : W.trace = 0) :
    T.state a b W = ((a : ℂ) - (b : ℂ)) • T.D W + (b : ℂ) • W := by
  rw [state_convex, hW, zero_smul, smul_zero, zero_add]

/-- The state map scales a traceless matrix that the dephasing map fixes by `a`. -/
theorem state_of_centered (a b : ℝ) {W : Matrix n n ℂ} (hW : W.trace = 0)
    (hD : T.D W = W) : T.state a b W = (a : ℂ) • W := by
  rw [T.state_of_trace_eq_zero a b hW, hD, ← add_smul, sub_add_cancel]

/-- The state map scales a matrix that the dephasing map annihilates by `b`. -/
theorem state_of_dephased (a b : ℝ) {W : Matrix n n ℂ} (hD : T.D W = 0) :
    T.state a b W = (b : ℂ) • W := by
  rw [T.state_of_trace_eq_zero a b (by rw [← T.trace_D, hD, Matrix.trace_zero]), hD,
    smul_zero, zero_add]

/-- For `0 ≤ b ≤ a ≤ 1` the state map preserves positive semidefinite operators. -/
theorem state_posSemidef {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ 1)
    {X : Matrix n n ℂ} (hX : X.PosSemidef) : (T.state a b X).PosSemidef := by
  rw [state_convex]
  have h1 : (0 : ℂ) ≤ 1 - (a : ℂ) := by exact_mod_cast sub_nonneg.mpr ha
  have h2 : (0 : ℂ) ≤ (a : ℂ) - (b : ℂ) := by exact_mod_cast sub_nonneg.mpr hba
  have h3 : (0 : ℂ) ≤ (b : ℂ) := by exact_mod_cast hb
  have hρ : S.rho.PosSemidef := S.rho_posDef.posSemidef
  exact ((hρ.smul hX.trace_nonneg |>.smul h1).add ((T.posSemidef X hX).smul h2)).add
    (hX.smul h3)

/-- The kernel of any finite family of observables with `heisenberg a b` inserted is
positive semidefinite for nonnegative scalars. -/
theorem insertedKernel_posSemidef {ι : Type*} [Finite ι] {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (M : ι → Matrix n n ℂ) :
    (S.insertedKernel M (T.heisenberg a b)).PosSemidef :=
  T.sectors.insertedKernel_posSemidef (scalars_nonneg ha hb) M

section Transfer
variable {ι : Type*} [Fintype ι] {K : Matrix ι ι ℂ} {M : ι → Matrix n n ℂ}

omit [Fintype ι] in
/-- A family whose span is closed under the expectation and the dephasing map is preserved
by the three sector maps. -/
theorem sector_mem_span (hE : ∀ u, expectation S (M u) ∈ Submodule.span ℂ (Set.range M))
    (hD : ∀ u, T.D (M u) ∈ Submodule.span ℂ (Set.range M)) (k : Fin 3) (u : ι) :
    T.sectors.P k (M u) ∈ Submodule.span ℂ (Set.range M) := by
  have hM : M u ∈ Submodule.span ℂ (Set.range M) := Submodule.subset_span ⟨u, rfl⟩
  fin_cases k
  · exact hE u
  · exact Submodule.sub_mem _ (hD u) (hE u)
  · exact Submodule.sub_mem _ hM (hD u)

omit [Fintype ι] in
/-- A span containing the identity is closed under the expectation. -/
theorem expectation_mem_span (h1 : (1 : Matrix n n ℂ) ∈ Submodule.span ℂ (Set.range M))
    (u : ι) : expectation S (M u) ∈ Submodule.span ℂ (Set.range M) := by
  rw [expectation_apply]
  exact Submodule.smul_mem _ _ h1

variable (hK : K.PosSemidef) (hKM : K = S.formKernel M)
variable (hE : ∀ u, expectation S (M u) ∈ Submodule.span ℂ (Set.range M))
variable (hD : ∀ u, T.D (M u) ∈ Submodule.span ℂ (Set.range M))

/-- The action of `heisenberg a b` on the reconstructed space of the observables. -/
def transfer (a b : ℝ) : Space K hK →ₗ[ℂ] Space K hK :=
  T.sectors.transfer hK hKM (T.sector_mem_span hE hD) ![1, (a : ℂ), (b : ℂ)]

/-- In coordinates the action is `heisenberg a b`. -/
theorem coordinates_transfer (a b : ℝ) (z : Space K hK) :
    S.coordinates hK hKM (T.transfer hK hKM hE hD a b z) =
      T.heisenberg a b (S.coordinates hK hKM z) :=
  T.sectors.coordinates_transfer hK hKM _ _ z

/-- Scalars multiply under composition of the actions. -/
theorem transfer_comp (a b c d : ℝ) (z : Space K hK) :
    T.transfer hK hKM hE hD a b (T.transfer hK hKM hE hD c d z) =
      T.transfer hK hKM hE hD (a * c) (b * d) z := by
  apply S.coordinates_injective hK hKM
  simp only [coordinates_transfer, heisenberg_comp]

theorem transfer_id (z : Space K hK) : T.transfer hK hKM hE hD 1 1 z = z := by
  apply S.coordinates_injective hK hKM
  rw [coordinates_transfer, heisenberg_id]

theorem transfer_isSymmetric (a b : ℝ) : (T.transfer hK hKM hE hD a b).IsSymmetric :=
  T.sectors.transfer_isSymmetric hK hKM _ fun k => by
    fin_cases k <;> simp

/-- Nonnegative scalars act positively. -/
theorem transfer_isPositive {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (T.transfer hK hKM hE hD a b).IsPositive :=
  T.sectors.transfer_isPositive hK hKM _ (scalars_nonneg ha hb)

/-- Scalars of modulus at most one act as a contraction. -/
theorem norm_transfer_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (z : Space K hK) :
    ‖T.transfer hK hKM hE hD a b z‖ ≤ ‖z‖ := by
  have h := T.sectors.norm_transfer_le hK hKM (T.sector_mem_span hE hD)
    (c := ![1, (a : ℂ), (b : ℂ)]) (r := 1) (fun k => by
      fin_cases k
      · simp
      · simpa using ha
      · simpa using hb) z
  rwa [one_mul] at h

/-- A class whose observable is centered and retained is scaled by the first scalar. -/
theorem transfer_of_centered (a b : ℝ) {z : Space K hK}
    (hd : T.D (S.coordinates hK hKM z) = S.coordinates hK hKM z)
    (he : expectation S (S.coordinates hK hKM z) = 0) :
    T.transfer hK hKM hE hD a b z = (a : ℂ) • z := by
  apply S.coordinates_injective hK hKM
  rw [coordinates_transfer, T.heisenberg_of_centered a b hd he, map_smul]

/-- A class whose observable is dephased is scaled by the second scalar. -/
theorem transfer_of_dephased (a b : ℝ) {z : Space K hK}
    (hd : T.D (S.coordinates hK hKM z) = 0) :
    T.transfer hK hKM hE hD a b z = (b : ℂ) • z := by
  apply S.coordinates_injective hK hKM
  rw [coordinates_transfer, T.heisenberg_of_dephased a b hd, map_smul]

/-- The projection onto the classes of the multiples of the identity. -/
def scalarProjection : Space K hK →ₗ[ℂ] Space K hK := T.transfer hK hKM hE hD 0 0

/-- In coordinates the scalar projection is the expectation. -/
theorem coordinates_scalarProjection (z : Space K hK) :
    S.coordinates hK hKM (T.scalarProjection hK hKM hE hD z) =
      expectation S (S.coordinates hK hKM z) := by
  rw [scalarProjection, coordinates_transfer, heisenberg_apply]
  simp

theorem scalarProjection_idem (z : Space K hK) :
    T.scalarProjection hK hKM hE hD (T.scalarProjection hK hKM hE hD z) =
      T.scalarProjection hK hKM hE hD z := by
  apply S.coordinates_injective hK hKM
  rw [coordinates_scalarProjection, coordinates_scalarProjection, expectation_idem]

theorem scalarProjection_isSymmetric : (T.scalarProjection hK hKM hE hD).IsSymmetric :=
  T.transfer_isSymmetric hK hKM hE hD 0 0

/-- Away from the scalar sector the action is bounded by the larger modulus of the two
scalars. -/
theorem norm_transfer_sub_le (a b : ℝ) (z : Space K hK) :
    ‖(T.transfer hK hKM hE hD a b - T.scalarProjection hK hKM hE hD) z‖ ≤
      max |a| |b| * ‖z‖ := by
  rw [scalarProjection, transfer, transfer, ← Sectors.transfer_sub]
  refine T.sectors.norm_transfer_le hK hKM _ (fun k => ?_) z
  fin_cases k
  · simp
  · simp
  · simp

/-- A centered retained class attains the modulus of the first scalar. -/
theorem norm_transfer_sub_of_centered (a b : ℝ) {z : Space K hK}
    (hd : T.D (S.coordinates hK hKM z) = S.coordinates hK hKM z)
    (he : expectation S (S.coordinates hK hKM z) = 0) :
    ‖(T.transfer hK hKM hE hD a b - T.scalarProjection hK hKM hE hD) z‖ = |a| * ‖z‖ := by
  have hP : T.scalarProjection hK hKM hE hD z = 0 := by
    apply S.coordinates_injective hK hKM
    rw [coordinates_scalarProjection, he, map_zero]
  rw [LinearMap.sub_apply, hP, sub_zero, T.transfer_of_centered hK hKM hE hD a b hd he,
    norm_smul, Complex.norm_real, Real.norm_eq_abs]

/-- A dephased class attains the modulus of the second scalar. -/
theorem norm_transfer_sub_of_dephased (a b : ℝ) {z : Space K hK}
    (hd : T.D (S.coordinates hK hKM z) = 0) :
    ‖(T.transfer hK hKM hE hD a b - T.scalarProjection hK hKM hE hD) z‖ = |b| * ‖z‖ := by
  have hP : T.scalarProjection hK hKM hE hD z = 0 := by
    apply S.coordinates_injective hK hKM
    rw [coordinates_scalarProjection, ← T.expectation_D, hd, map_zero, map_zero]
  rw [LinearMap.sub_apply, hP, sub_zero, T.transfer_of_dephased hK hKM hE hD a b hd,
    norm_smul, Complex.norm_real, Real.norm_eq_abs]

/-- When the first scalar dominates in modulus, the operator norm away from the scalar
sector is its modulus, as soon as the family has a nonzero centered retained class. -/
theorem opNorm_transfer_sub {a b : ℝ} (hba : |b| ≤ |a|) {z : Space K hK} (hz : z ≠ 0)
    (hd : T.D (S.coordinates hK hKM z) = S.coordinates hK hKM z)
    (he : expectation S (S.coordinates hK hKM z) = 0) :
    ‖LinearMap.toContinuousLinearMap
        (T.transfer hK hKM hE hD a b - T.scalarProjection hK hKM hE hD)‖ = |a| := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg a) fun z => ?_
    have h := T.norm_transfer_sub_le hK hKM hE hD a b z
    rwa [max_eq_left hba] at h
  · have h := (LinearMap.toContinuousLinearMap
      (T.transfer hK hKM hE hD a b - T.scalarProjection hK hKM hE hD)).le_opNorm z
    rw [LinearMap.coe_toContinuousLinearMap',
      T.norm_transfer_sub_of_centered hK hKM hE hD a b hd he] at h
    exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hz)

/-- When the second scalar dominates in modulus, the operator norm away from the scalar
sector is its modulus, as soon as the family has a nonzero dephased class. -/
theorem opNorm_transfer_sub_of_dephased {a b : ℝ} (hab : |a| ≤ |b|) {z : Space K hK}
    (hz : z ≠ 0) (hd : T.D (S.coordinates hK hKM z) = 0) :
    ‖LinearMap.toContinuousLinearMap
        (T.transfer hK hKM hE hD a b - T.scalarProjection hK hKM hE hD)‖ = |b| := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg b) fun z => ?_
    have h := T.norm_transfer_sub_le hK hKM hE hD a b z
    rwa [max_eq_right hab] at h
  · have h := (LinearMap.toContinuousLinearMap
      (T.transfer hK hKM hE hD a b - T.scalarProjection hK hKM hE hD)).le_opNorm z
    rw [LinearMap.coe_toContinuousLinearMap',
      T.norm_transfer_sub_of_dephased hK hKM hE hD a b hd] at h
    exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hz)

/-- The inserted kernel is the matrix element of the action. -/
theorem pairing_insertedKernel (a b : ℝ) (x y : Coefficients hK) :
    pairing (S.insertedKernel M (T.heisenberg a b)) x y =
      ⟪FinitePositiveKernel.mk K hK x,
        T.transfer hK hKM hE hD a b (FinitePositiveKernel.mk K hK y)⟫_ℂ :=
  S.pairing_insertedKernel hK hKM
    (Sectors.spectral_mem_span _ (T.sector_mem_span hE hD) _) x y

end Transfer

end Dephasing

/-- A period of reset at rate `gamma` and dephasing at rate `eta`. -/
structure Slice where
  /-- The reset rate. -/
  gamma : ℝ
  /-- The dephasing rate. -/
  eta : ℝ
  /-- The duration. -/
  duration : ℝ
  /-- The reset rate is nonnegative. -/
  gamma_nonneg : 0 ≤ gamma
  /-- The dephasing rate is nonnegative. -/
  eta_nonneg : 0 ≤ eta
  /-- The duration is nonnegative. -/
  duration_nonneg : 0 ≤ duration

/-- A schedule is a list of slices. -/
abbrev Schedule := List Slice

/-- The accumulated reset dose. -/
def resetDose : Schedule → ℝ
  | [] => 0
  | h :: t => h.gamma * h.duration + resetDose t

/-- The accumulated dephasing dose. -/
def dephasingDose : Schedule → ℝ
  | [] => 0
  | h :: t => h.eta * h.duration + dephasingDose t

/-- The scalar of the centered retained sector. -/
def alpha (s : Schedule) : ℝ := Real.exp (-resetDose s)

/-- The scalar of the dephased sector. -/
def beta (s : Schedule) : ℝ := Real.exp (-(resetDose s + dephasingDose s))

theorem resetDose_nonneg (s : Schedule) : 0 ≤ resetDose s := by
  induction s with
  | nil => exact le_rfl
  | cons h t ih => exact add_nonneg (mul_nonneg h.gamma_nonneg h.duration_nonneg) ih

theorem dephasingDose_nonneg (s : Schedule) : 0 ≤ dephasingDose s := by
  induction s with
  | nil => exact le_rfl
  | cons h t ih => exact add_nonneg (mul_nonneg h.eta_nonneg h.duration_nonneg) ih

theorem resetDose_append (s t : Schedule) : resetDose (s ++ t) = resetDose s + resetDose t := by
  induction s with
  | nil => simp [resetDose]
  | cons h s ih => simp [resetDose, ih, add_assoc]

theorem dephasingDose_append (s t : Schedule) :
    dephasingDose (s ++ t) = dephasingDose s + dephasingDose t := by
  induction s with
  | nil => simp [dephasingDose]
  | cons h s ih => simp [dephasingDose, ih, add_assoc]

/-- The total duration of a schedule. -/
def elapsed : Schedule → ℝ
  | [] => 0
  | h :: t => h.duration + elapsed t

/-- The total duration is nonnegative. -/
theorem elapsed_nonneg (s : Schedule) : 0 ≤ elapsed s := by
  induction s with
  | nil => exact le_rfl
  | cons h t ih => exact add_nonneg h.duration_nonneg ih

/-- Durations add under concatenation. -/
theorem elapsed_append (s t : Schedule) : elapsed (s ++ t) = elapsed s + elapsed t := by
  induction s with
  | nil => simp [elapsed]
  | cons h s ih => simp [elapsed, ih, add_assoc]

theorem alpha_nil : alpha [] = 1 := by simp [alpha, resetDose]

theorem beta_nil : beta [] = 1 := by simp [beta, resetDose, dephasingDose]

theorem alpha_singleton (h : Slice) : alpha [h] = Real.exp (-h.gamma * h.duration) := by
  simp [alpha, resetDose]

theorem beta_singleton (h : Slice) :
    beta [h] = Real.exp (-(h.gamma + h.eta) * h.duration) := by
  simp only [beta, resetDose, dephasingDose, add_zero]
  congr 1
  ring

theorem alpha_append (s t : Schedule) : alpha (s ++ t) = alpha s * alpha t := by
  simp only [alpha, resetDose_append, neg_add, Real.exp_add]

theorem beta_append (s t : Schedule) : beta (s ++ t) = beta s * beta t := by
  unfold beta
  rw [resetDose_append, dephasingDose_append,
    show -(resetDose s + resetDose t + (dephasingDose s + dephasingDose t)) =
      -(resetDose s + dephasingDose s) + -(resetDose t + dephasingDose t) by ring,
    Real.exp_add]

theorem beta_pos (s : Schedule) : 0 < beta s := Real.exp_pos _

theorem alpha_pos (s : Schedule) : 0 < alpha s := Real.exp_pos _

/-- Dephasing only adds to the decay of the dephased sector. -/
theorem beta_le_alpha (s : Schedule) : beta s ≤ alpha s := by
  refine Real.exp_le_exp.mpr ?_
  have := dephasingDose_nonneg s
  linarith

theorem alpha_le_one (s : Schedule) : alpha s ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (resetDose_nonneg s))

theorem beta_le_one (s : Schedule) : beta s ≤ 1 := (beta_le_alpha s).trans (alpha_le_one s)

section Schedule
variable {n : Type*} [Fintype n] [DecidableEq n] {S : Root n} (T : Dephasing S)

/-- The Heisenberg action of a schedule. -/
def observable (s : Schedule) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  T.heisenberg (alpha s) (beta s)

/-- The state action of a schedule. -/
def scheduleState (s : Schedule) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  T.state (alpha s) (beta s)

theorem observable_nil (A : Matrix n n ℂ) : observable T [] A = A := by
  rw [observable, alpha_nil, beta_nil, Dephasing.heisenberg_id]

/-- Concatenated schedules compose. -/
theorem observable_append (s t : Schedule) (A : Matrix n n ℂ) :
    observable T (s ++ t) A = observable T s (observable T t A) := by
  rw [observable, observable, observable, Dephasing.heisenberg_comp, alpha_append,
    beta_append]

/-- A schedule acts slice by slice. -/
theorem observable_cons (h : Slice) (t : Schedule) (A : Matrix n n ℂ) :
    observable T (h :: t) A = observable T [h] (observable T t A) :=
  observable_append T [h] t A

/-- The actions of two schedules commute. -/
theorem observable_comm (s t : Schedule) (A : Matrix n n ℂ) :
    observable T s (observable T t A) = observable T t (observable T s A) := by
  rw [observable, observable, Dephasing.heisenberg_comp, Dephasing.heisenberg_comp,
    mul_comm (alpha s), mul_comm (beta s)]

theorem observable_one (s : Schedule) : observable T s 1 = 1 :=
  T.heisenberg_apply_one _ _

theorem scheduleState_nil (X : Matrix n n ℂ) : scheduleState T [] X = X := by
  rw [scheduleState, alpha_nil, beta_nil, Dephasing.state_apply]
  simp

/-- State chronology is head first: the state map of a concatenation applies the second
schedule after the first. The two orders agree because the maps commute. -/
theorem scheduleState_append (s t : Schedule) (X : Matrix n n ℂ) :
    scheduleState T (s ++ t) X = scheduleState T t (scheduleState T s X) := by
  rw [scheduleState, scheduleState, scheduleState, Dephasing.state_comp, alpha_append,
    beta_append, mul_comm (alpha t), mul_comm (beta t)]

theorem schedulePair (s : Schedule) :
    S.ReversiblePair (scheduleState T s) (observable T s) :=
  T.reversiblePair (alpha s) (beta s)

/-- Every schedule preserves positive semidefinite operators. -/
theorem scheduleState_posSemidef (s : Schedule) {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    (scheduleState T s X).PosSemidef :=
  T.state_posSemidef (beta_pos s).le (beta_le_alpha s) (alpha_le_one s) hX

theorem scheduleState_trace (s : Schedule) (X : Matrix n n ℂ) :
    (scheduleState T s X).trace = X.trace :=
  T.state_trace _ _ X

theorem scheduleState_rho (s : Schedule) : scheduleState T s S.rho = S.rho :=
  T.state_apply_rho _ _

/-- On a traceless matrix the reset part of the state action drops out. -/
theorem scheduleState_of_trace_eq_zero (s : Schedule) {W : Matrix n n ℂ} (hW : W.trace = 0) :
    scheduleState T s W = ((alpha s : ℂ) - (beta s : ℂ)) • T.D W + (beta s : ℂ) • W :=
  T.state_of_trace_eq_zero _ _ hW

/-- The state action scales a traceless matrix that the dephasing map fixes by `alpha`. -/
theorem scheduleState_of_centered (s : Schedule) {W : Matrix n n ℂ} (hW : W.trace = 0)
    (hD : T.D W = W) : scheduleState T s W = (alpha s : ℂ) • W :=
  T.state_of_centered _ _ hW hD

/-- The state action scales a matrix that the dephasing map annihilates by `beta`. -/
theorem scheduleState_of_dephased (s : Schedule) {W : Matrix n n ℂ} (hD : T.D W = 0) :
    scheduleState T s W = (beta s : ℂ) • W :=
  T.state_of_dephased _ _ hD

section Transfer
variable {ι : Type*} [Fintype ι] {K : Matrix ι ι ℂ} {M : ι → Matrix n n ℂ}
variable (hK : K.PosSemidef) (hKM : K = S.formKernel M)
variable (hE : ∀ u, expectation S (M u) ∈ Submodule.span ℂ (Set.range M))
variable (hD : ∀ u, T.D (M u) ∈ Submodule.span ℂ (Set.range M))

/-- The action of a schedule on the reconstructed space of the observables. -/
def scheduleTransfer (s : Schedule) : Space K hK →ₗ[ℂ] Space K hK :=
  T.transfer hK hKM hE hD (alpha s) (beta s)

/-- In coordinates the action is the Heisenberg action of the schedule. -/
theorem coordinates_scheduleTransfer (s : Schedule) (z : Space K hK) :
    S.coordinates hK hKM (scheduleTransfer T hK hKM hE hD s z) =
      observable T s (S.coordinates hK hKM z) :=
  T.coordinates_transfer hK hKM hE hD _ _ z

theorem scheduleTransfer_nil (z : Space K hK) : scheduleTransfer T hK hKM hE hD [] z = z := by
  rw [scheduleTransfer, alpha_nil, beta_nil, Dephasing.transfer_id]

/-- Concatenated schedules compose on the reconstructed space. -/
theorem scheduleTransfer_append (s t : Schedule) (z : Space K hK) :
    scheduleTransfer T hK hKM hE hD (s ++ t) z =
      scheduleTransfer T hK hKM hE hD s (scheduleTransfer T hK hKM hE hD t z) := by
  rw [scheduleTransfer, scheduleTransfer, scheduleTransfer, Dephasing.transfer_comp,
    alpha_append, beta_append]

/-- A schedule acts slice by slice on the reconstructed space. -/
theorem scheduleTransfer_cons (h : Slice) (t : Schedule) (z : Space K hK) :
    scheduleTransfer T hK hKM hE hD (h :: t) z =
      scheduleTransfer T hK hKM hE hD [h] (scheduleTransfer T hK hKM hE hD t z) :=
  scheduleTransfer_append T hK hKM hE hD [h] t z

theorem scheduleTransfer_isSymmetric (s : Schedule) :
    (scheduleTransfer T hK hKM hE hD s).IsSymmetric :=
  T.transfer_isSymmetric hK hKM hE hD _ _

/-- Every schedule acts positively. -/
theorem scheduleTransfer_isPositive (s : Schedule) :
    (scheduleTransfer T hK hKM hE hD s).IsPositive :=
  T.transfer_isPositive hK hKM hE hD (alpha_pos s).le (beta_pos s).le

/-- Every schedule acts as a contraction. -/
theorem norm_scheduleTransfer_le (s : Schedule) (z : Space K hK) :
    ‖scheduleTransfer T hK hKM hE hD s z‖ ≤ ‖z‖ :=
  T.norm_transfer_le hK hKM hE hD
    (by rw [abs_of_pos (alpha_pos s)]; exact alpha_le_one s)
    (by rw [abs_of_pos (beta_pos s)]; exact beta_le_one s) z

/-- Away from the scalar sector a schedule contracts by its reset scalar. -/
theorem norm_scheduleTransfer_sub_le (s : Schedule) (z : Space K hK) :
    ‖(scheduleTransfer T hK hKM hE hD s - T.scalarProjection hK hKM hE hD) z‖ ≤
      alpha s * ‖z‖ := by
  have h := T.norm_transfer_sub_le hK hKM hE hD (alpha s) (beta s) z
  rwa [abs_of_pos (alpha_pos s), abs_of_pos (beta_pos s),
    max_eq_left (beta_le_alpha s)] at h

/-- The operator norm of a schedule away from the scalar sector is its reset scalar, as
soon as the family has a nonzero centered retained class. -/
theorem opNorm_scheduleTransfer_sub (s : Schedule) {z : Space K hK} (hz : z ≠ 0)
    (hd : T.D (S.coordinates hK hKM z) = S.coordinates hK hKM z)
    (he : expectation S (S.coordinates hK hKM z) = 0) :
    ‖LinearMap.toContinuousLinearMap
        (scheduleTransfer T hK hKM hE hD s - T.scalarProjection hK hKM hE hD)‖ = alpha s := by
  have h := T.opNorm_transfer_sub hK hKM hE hD (a := alpha s) (b := beta s)
    (by rw [abs_of_pos (alpha_pos s), abs_of_pos (beta_pos s)]; exact beta_le_alpha s)
    hz hd he
  rwa [abs_of_pos (alpha_pos s)] at h

end Transfer

section Kernel
variable {ι : Type*} (M : ι → Matrix n n ℂ)

/-- The kernel of a family of observables with a schedule inserted. -/
def kernel (s : Schedule) : Matrix ι ι ℂ := S.insertedKernel M (observable T s)

theorem kernel_apply (s : Schedule) (u v : ι) :
    kernel T M s u v = S.form (M u) (observable T s (M v)) := rfl

/-- The kernel is the trace of the later observable against the evolved state-side image
of the earlier one. -/
theorem kernel_trace (s : Schedule) (u v : ι) :
    kernel T M s u v = (M v * scheduleState T s (S.Gamma (M u)ᴴ)).trace :=
  S.form_map_eq_trace (schedulePair T s).dual _ _

theorem kernel_nil : kernel T M [] = S.formKernel M := by
  ext u v
  rw [kernel_apply, observable_nil]
  rfl

/-- The kernel of every schedule is positive semidefinite, for any finite family of
observables. -/
theorem kernel_posSemidef [Finite ι] (s : Schedule) : (kernel T M s).PosSemidef :=
  T.insertedKernel_posSemidef (alpha_pos s).le (beta_pos s).le M

/-- For observables summing to the identity the entries of the kernel sum to one. -/
theorem kernel_sum [Fintype ι] (s : Schedule) (hM : ∑ u, M u = 1) :
    ∑ u, ∑ v, kernel T M s u v = 1 :=
  S.sum_insertedKernel M (observable_one T s) hM

theorem kernel_sum_re [Fintype ι] (s : Schedule) (hM : ∑ u, M u = 1) :
    ∑ u, ∑ v, (kernel T M s u v).re = 1 := by
  have h := congrArg Complex.re (kernel_sum T M s hM)
  simpa [Complex.re_sum] using h

variable {M} [Fintype ι] {K : Matrix ι ι ℂ} (hK : K.PosSemidef) (hKM : K = S.formKernel M)
variable (hE : ∀ u, expectation S (M u) ∈ Submodule.span ℂ (Set.range M))
variable (hD : ∀ u, T.D (M u) ∈ Submodule.span ℂ (Set.range M))

/-- The kernel is the matrix element of the schedule's action. -/
theorem kernel_pairing (s : Schedule) (x y : Coefficients hK) :
    pairing (kernel T M s) x y =
      ⟪FinitePositiveKernel.mk K hK x,
        scheduleTransfer T hK hKM hE hD s (FinitePositiveKernel.mk K hK y)⟫_ℂ :=
  T.pairing_insertedKernel hK hKM hE hD _ _ x y

end Kernel

end Schedule

section Diagonal
variable {n : Type*} [DecidableEq n]

/-- The diagonal part of an observable. -/
def diagonalPart : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  (Matrix.diagonalLinearMap n ℂ ℂ).comp (Matrix.diagLinearMap n ℂ ℂ)

theorem diagonalPart_apply (A : Matrix n n ℂ) : diagonalPart A = diagonal fun i => A i i := rfl

theorem diagonalPart_idem (A : Matrix n n ℂ) :
    diagonalPart (diagonalPart A) = diagonalPart A := by
  simp [diagonalPart_apply]

theorem diagonalPart_one : diagonalPart (1 : Matrix n n ℂ) = 1 := by
  simp [diagonalPart_apply, ← diagonal_one]

theorem diagonalPart_adjoint (A : Matrix n n ℂ) : (diagonalPart A)ᴴ = diagonalPart Aᴴ := by
  simp [diagonalPart_apply, diagonal_conjTranspose]

variable [Fintype n]

theorem diagonalPart_conj (d : n → ℂ) (A : Matrix n n ℂ) :
    diagonalPart (diagonal d * A * diagonal d) = diagonal d * diagonalPart A * diagonal d := by
  simp [diagonalPart_apply, diagonal_mul, mul_diagonal, diagonal_mul_diagonal]

theorem trace_mul_diagonalPart (A X : Matrix n n ℂ) :
    (A * diagonalPart X).trace = (diagonalPart A * X).trace := by
  simp [diagonalPart_apply, Matrix.trace, mul_diagonal, diagonal_mul]

variable (w : n → ℝ) (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)

/-- The diagonal part is a compatible dephasing map for a diagonal faithful state. -/
def diagonalDephasing : Dephasing (Root.ofWeights w hw hsum) where
  D := diagonalPart
  pair :=
    ⟨fun A X => trace_mul_diagonalPart A X,
      fun A => by
        rw [Root.Gamma_apply, Root.Gamma_apply, Root.ofWeights_R]
        exact diagonalPart_conj _ A,
      fun A => diagonalPart_adjoint A⟩
  idem := diagonalPart_idem
  map_one := diagonalPart_one
  posSemidef X hX := Matrix.PosSemidef.diagonal fun i => hX.diag_nonneg

end Diagonal

section Check

/-- One unit of reset and dephasing rate for the time `log 2`. -/
def logTwoSlice : Slice :=
  ⟨1, 1, Real.log 2, zero_le_one, zero_le_one, Real.log_nonneg (by norm_num)⟩

theorem logTwo_coefficients : alpha [logTwoSlice] = 1 / 2 ∧ beta [logTwoSlice] = 1 / 4 := by
  have hl : Real.exp (-Real.log 2) = (1 : ℝ) / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hb : Real.exp (-(Real.log 2 + Real.log 2)) = (1 : ℝ) / 4 := by
    rw [neg_add, Real.exp_add, hl]
    norm_num
  constructor
  · simpa [alpha, resetDose, logTwoSlice] using hl
  · simpa [beta, resetDose, dephasingDose, logTwoSlice] using hb

/-- The diagonal dephasing map at the qubit with weights `16/25` and `9/25`. -/
def qubitDephasing : Dephasing qubitRoot := diagonalDephasing _ _ _

/-- At the qubit with weights `16/25` and `9/25` the schedule `logTwoSlice` halves the
centered diagonal part and quarters the off-diagonal part of the observable
`!![1, 1; 1, 0]`. -/
theorem logTwo_observable_check :
    observable qubitDephasing [logTwoSlice] !![1, 1; 1, 0] =
      !![41 / 50, 1 / 4; 1 / 4, 8 / 25] := by
  rw [observable, logTwo_coefficients.1, logTwo_coefficients.2, Dephasing.heisenberg_apply,
    expectation_apply]
  have hρ : qubitRoot.rho = diagonal fun i => (((![16 / 25, 9 / 25] : Fin 2 → ℝ) i : ℝ) : ℂ) :=
    Root.ofWeights_rho _ _ _
  rw [hρ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitDephasing, diagonalDephasing, diagonalPart_apply, Matrix.trace_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

end Check

end SKEFTHawking.FiniteDephasingSchedule
