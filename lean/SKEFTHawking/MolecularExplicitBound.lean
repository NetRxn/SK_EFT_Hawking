/-
Portions adapted from lean_dft (https://github.com/hyllios/lean_dft, commit 3f73d0f5),
Copyright (c) 2026 Miguel A. L. Marques and lean_dft contributors, Apache 2.0; a copy of the
licence is at docs/third-party/lean_dft-Apache-2.0.txt. Changed here:
`integrable_norm_fderiv_sq'` is its `integrable_norm_fderiv_sq` for any finite-dimensional
space; `molecularHamiltonian_energy_ge`, the opening of `schwartz_energy_ge` and
`molecularHamiltonian_closure_energy_ge` follow the proofs of its
`coulombHamiltonian_bddBelow_schwartz` and `coulombHamiltonian_bddBelow`, for `N` electrons.
-/
import SKEFTHawking.MolecularGroundState
import SKEFTHawking.HydrogenHamiltonian
import SKEFTHawking.HydrogenFormLowerBound

/-!
# An explicit lower bound for the molecular Hamiltonian

For `N` electrons of mass `m` in the field of nuclei with charges `Z_p`, with unit Coulomb
couplings and PhysLib's `ℏ`, the molecular Hamiltonian satisfies

  `re ⟨H ψ, ψ⟩ ≥ -(N Z² m / (2 ℏ²)) ‖ψ‖²`,  `Z = Σ_p max(Z_p, 0)`,

on the domain of its closure, and the same bound holds on the antisymmetric subspace with
spin. With unit couplings one Hartree is `m / ℏ²`, so this is `-N Z² / 2` Hartree.

## Route

* `hydrogen_lower_scaled`: the sharp one-centre inequality
  `2 c ∫ |f|²/|x - a| ≤ ∫ |f|² + c² ∫ |∇f|²` for every `c > 0`, from the `c = 1` case
  (`SchwartzMap.hydrogen_lower_partialSqOf`, taken from lean_dft) by dilation. That the
  constant cannot be improved is not proved here.
* `attraction_le`: the same for electron `i` and a nucleus at `R` in the configuration space,
  with only the three derivatives of electron `i` on the right.
* `schwartz_energy_ge`: the repulsion is dropped, each charge is replaced by its positive
  part, and `c = ℏ² / (m Z)` balances the kinetic energy against the attraction.
* `molecularHamiltonian_closure_energy_ge`, `antisymmetricHamiltonianClosed_energy_ge`,
  `neg_coulombEnergyBound_le_groundStateEnergy`: the closure, the antisymmetric subspace and
  the ground-state energy.
* `atom_groundStateEnergy_ge`, `helium_groundStateEnergy_ge`: one nucleus; helium has
  `E₀ ≥ -4 m / ℏ²`.

## Scope

The bound ignores the electron repulsion and the exclusion principle: it is the value for
`N` independent electrons, each bound to the total charge `Z` at one point. For helium that is
`-4` Hartree. Nothing is proved here about how close the bound is to the ground-state energy, or
whether it is attained. For one electron and one nucleus of positive charge it is attained
(`groundStateEnergy_one_electron` and `exists_isCoulombGroundState_one_electron` in
`CoulombHohenbergKohn`).
-/

namespace SKEFTHawking.DFT

open MeasureTheory Module QuantumMechanics
open scoped SchwartzMap

/-! ### The sharp one-centre bound at every length scale -/

section Scaled
variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma partialSqOf_smul (b : OrthonormalBasis (Fin d) ℝ V) (S : Finset (Fin d)) (a x : V)
    {c : ℝ} (hc : c ≠ 0) :
    SchwartzMap.partialSqOf b S a (c • x) = c ^ 2 * SchwartzMap.partialSqOf b S (c⁻¹ • a) x := by
  unfold SchwartzMap.partialSqOf
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : c • x - a = c • (x - c⁻¹ • a) := by rw [smul_sub, smul_smul, mul_inv_cancel₀ hc, one_smul]
  rw [this, inner_smul_right, mul_pow]

/-- The sharp one-centre bound at every length scale. -/
theorem hydrogen_lower_scaled (b : OrthonormalBasis (Fin d) ℝ V) (S : Finset (Fin d)) (a : V)
    (hS : S.card = 3) (f : 𝓢(V, F)) {c : ℝ} (hc : 0 < c) :
    2 * c * (∫ x, ‖f x‖ ^ 2 / Real.sqrt (SchwartzMap.partialSqOf b S a x)) ≤
      (∫ x, ‖f x‖ ^ 2) + c ^ 2 * ∫ x, ∑ i ∈ S, ‖fderiv ℝ f x (b i)‖ ^ 2 := by
  set L : V ≃L[ℝ] V := (LinearEquiv.smulOfNeZero ℝ V c hc.ne').toContinuousLinearEquiv with hL
  have hLx : ∀ x, L x = c • x := fun x => rfl
  set g : 𝓢(V, F) := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ L f with hg
  have hgx : ∀ x, g x = f (c • x) := fun x => rfl
  have h := SchwartzMap.hydrogen_lower_partialSqOf b S (c⁻¹ • a) hS g
  have e1 : ∀ x, ‖g x‖ ^ 2 / Real.sqrt (SchwartzMap.partialSqOf b S (c⁻¹ • a) x)
      = c * (fun y => ‖f y‖ ^ 2 / Real.sqrt (SchwartzMap.partialSqOf b S a y)) (c • x) := by
    intro x
    show _ = c * (‖f (c • x)‖ ^ 2 / Real.sqrt (SchwartzMap.partialSqOf b S a (c • x)))
    rw [partialSqOf_smul b S a x hc.ne', Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, hgx,
      ← mul_div_assoc, mul_div_mul_left _ _ hc.ne']
  have e2 : ∀ x, ‖g x‖ ^ 2 = (fun y => ‖f y‖ ^ 2) (c • x) := fun x => rfl
  have e3 : ∀ x, ∑ i ∈ S, ‖fderiv ℝ g x (b i)‖ ^ 2
      = c ^ 2 * (fun y => ∑ i ∈ S, ‖fderiv ℝ f y (b i)‖ ^ 2) (c • x) := by
    intro x
    show _ = c ^ 2 * ∑ i ∈ S, ‖fderiv ℝ f (c • x) (b i)‖ ^ 2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hfg : (g : V → F) = f ∘ L := rfl
    rw [hfg, L.comp_right_fderiv]
    show ‖fderiv ℝ f (L x) (L (b i))‖ ^ 2 = _
    rw [hLx, hLx, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp_rw [e1, e2, e3] at h
  have i1 := Measure.integral_comp_smul (μ := (volume : Measure V))
    (fun y => ‖f y‖ ^ 2 / Real.sqrt (SchwartzMap.partialSqOf b S a y)) c
  have i2 := Measure.integral_comp_smul (μ := (volume : Measure V)) (fun y => ‖f y‖ ^ 2) c
  have i3 := Measure.integral_comp_smul (μ := (volume : Measure V))
    (fun y => ∑ i ∈ S, ‖fderiv ℝ f y (b i)‖ ^ 2) c
  beta_reduce at i1 i2 i3
  rw [integral_const_mul, integral_const_mul, i1, i2, i3] at h
  set k : ℝ := |(c ^ finrank ℝ V)⁻¹| with hk
  have hk0 : 0 < k := abs_pos.mpr (inv_ne_zero (pow_ne_zero _ hc.ne'))
  simp only [smul_eq_mul] at h
  have h' : k * (2 * c * (∫ x, ‖f x‖ ^ 2 / Real.sqrt (SchwartzMap.partialSqOf b S a x)))
      ≤ k * ((∫ x, ‖f x‖ ^ 2) + c ^ 2 * ∫ x, ∑ i ∈ S, ‖fderiv ℝ f x (b i)‖ ^ 2) := by
    linarith
  exact le_of_mul_le_mul_left h' hk0
/-- `‖∂_v h‖²` is integrable for a Schwartz function `h` on any finite-dimensional space. -/
lemma integrable_norm_fderiv_sq' (h : 𝓢(V, F)) (v : V) :
    Integrable (fun x => ‖fderiv ℝ h x v‖ ^ 2) := by
  refine (SchwartzMap.integrable_norm_sq (SchwartzMap.fderivCLM ℝ V F h)).const_mul (‖v‖ ^ 2)
    |>.mono' ((h.smooth ⊤).continuous_fderiv (by simp) |>.clm_apply continuous_const |>.norm.pow 2
      |>.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), SchwartzMap.fderivCLM_apply, ← mul_pow]
  gcongr
  rw [mul_comm]; exact (fderiv ℝ h x).le_opNorm v

end Scaled

/-! ### One electron and one nucleus in the molecular configuration space -/

section Geometry
variable {N : ℕ}

/-- The index in `Fin (3 * N)` of coordinate `j` of electron `i`. -/
def eidx (i : Fin N) (j : Fin 3) : Fin (3 * N) :=
  ⟨3 * (i : ℕ) + (j : ℕ), by have := i.2; have := j.2; omega⟩

lemma eidx_injective (i : Fin N) : Function.Injective (eidx i) := by
  intro j k h
  have := congrArg Fin.val h
  simp only [eidx] at this
  exact Fin.ext (by omega)

lemma eidx_injective2 : Function.Injective (fun p : Fin N × Fin 3 => eidx p.1 p.2) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  have h' : 3 * (i : ℕ) + (j : ℕ) = 3 * (i' : ℕ) + (j' : ℕ) := congrArg Fin.val h
  have hj := j.2; have hj' := j'.2
  exact Prod.ext (Fin.ext (show (i : ℕ) = i' by omega)) (Fin.ext (show (j : ℕ) = j' by omega))

/-- The point of configuration space whose electron-`i` coordinates are `R` and whose other
coordinates vanish. -/
noncomputable def nucleusCentre (i : Fin N) (R : Space 3) : Space (3 * N) :=
  ∑ j, R j • Space.basis (eidx i j)

lemma nucleusCentre_apply (i : Fin N) (R : Space 3) (j : Fin 3) :
    inner ℝ (Space.basis (eidx i j)) (nucleusCentre i R) = R j := by
  unfold nucleusCentre
  rw [inner_sum]
  simp only [real_inner_smul_right, Space.basis_inner, Space.basis_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    have : eidx i k ≠ eidx i j := fun h => hk (eidx_injective i h)
    simp [this]
  · simp

/-- The distance of electron `i` from a nucleus at `R`, as a partial distance in the three
coordinates of that electron. -/
lemma sqrt_partialSqOf_eq (i : Fin N) (R : Space 3) (x : Space (3 * N)) :
    Real.sqrt (SchwartzMap.partialSqOf (Space.basis (d := 3 * N)) (Finset.univ.image (eidx i))
      (nucleusCentre i R) x) = ‖electronPos x i - R‖ := by
  rw [Space.norm_eq]
  congr 1
  unfold SchwartzMap.partialSqOf
  rw [Finset.sum_image fun j _ k _ h => eidx_injective i h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_sub_right, nucleusCentre_apply, Space.basis_inner, Space.sub_apply]
  rfl

end Geometry

/-! ### One electron in the field of one nucleus -/

section OneElectron
variable {N : ℕ}

lemma partialSqOf_eq (i : Fin N) (R : Space 3) (x : Space (3 * N)) :
    SchwartzMap.partialSqOf (Space.basis (d := 3 * N)) (Finset.univ.image (eidx i))
      (nucleusCentre i R) x = ‖electronPos x i - R‖ ^ 2 := by
  rw [← sqrt_partialSqOf_eq, Real.sq_sqrt]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma card_image_eidx (i : Fin N) : (Finset.univ.image (eidx i)).card = 3 := by
  rw [Finset.card_image_of_injective _ (eidx_injective i)]; simp

/-- `|f|² / |x_i - R|` is integrable for Schwartz `f`. -/
lemma integrable_attraction (i : Fin N) (R : Space 3) (f : 𝓢(Space (3 * N), ℂ)) :
    Integrable (fun x => ‖f x‖ ^ 2 / ‖electronPos x i - R‖) := by
  have h1 : Integrable (fun x : Space (3 * N) => ‖f x‖ ^ 2) := SchwartzMap.integrable_norm_sq f
  have h2 : Integrable (fun x : Space (3 * N) => ‖f x‖ ^ 2 / ‖electronPos x i - R‖ ^ 2) := by
    have := SchwartzMap.integrable_norm_sq_div_partialSqOf (Space.basis (d := 3 * N))
      (Finset.univ.image (eidx i)) (nucleusCentre i R) (card_image_eidx i).ge f
    simpa only [partialSqOf_eq] using this
  refine (h1.add h2).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · have hc : Continuous fun x : Space (3 * N) => ‖electronPos x i - R‖ :=
      ((electronPos_continuous i).sub continuous_const).norm
    exact ((f.continuous.norm.pow 2).measurable.div hc.measurable).aestronglyMeasurable
  · have hr : 0 ≤ ‖electronPos x i - R‖ := norm_nonneg _
    have ht : 0 ≤ ‖f x‖ ^ 2 := sq_nonneg _
    rw [Real.norm_of_nonneg (div_nonneg ht hr)]
    show _ ≤ ‖f x‖ ^ 2 + ‖f x‖ ^ 2 / ‖electronPos x i - R‖ ^ 2
    rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
    have hs : 0 ≤ ‖electronPos x i - R‖⁻¹ := inv_nonneg.2 hr
    nlinarith [mul_nonneg ht (sq_nonneg (‖electronPos x i - R‖⁻¹ - 1)), mul_nonneg ht hs]

/-- **One electron, one nucleus, every length scale.** For Schwartz `f` on the configuration
space and `c > 0`: `2 c ∫ |f|²/|x_i - R| ≤ ∫ |f|² + c² Σ_j ∫ |∂_{i,j} f|²`. -/
theorem attraction_le (i : Fin N) (R : Space 3) (f : 𝓢(Space (3 * N), ℂ)) {c : ℝ} (hc : 0 < c) :
    2 * c * (∫ x, ‖f x‖ ^ 2 / ‖electronPos x i - R‖) ≤
      (∫ x, ‖f x‖ ^ 2) + c ^ 2 * ∑ j, ∫ x, ‖fderiv ℝ f x (Space.basis (eidx i j))‖ ^ 2 := by
  have h := hydrogen_lower_scaled (Space.basis (d := 3 * N)) (Finset.univ.image (eidx i))
    (nucleusCentre i R) (card_image_eidx i) f hc
  simp_rw [sqrt_partialSqOf_eq, Finset.sum_image fun j _ k _ h => eidx_injective i h] at h
  rwa [integral_finsetSum _ fun j _ => integrable_norm_fderiv_sq' f _] at h

end OneElectron


/-! ### The energy form on Schwartz functions -/

section Form
open QM.Schrodinger QuantumMechanics.SpaceDHilbertSpace QuantumMechanics.SpaceDQuantumSystem
variable {N : ℕ}

/-- The total attracting nuclear charge `Z = Σ_p max(Z_p, 0)`. -/
noncomputable def attractingCharge (nuclei : Finset (Space 3 × ℝ)) : ℝ :=
  ∑ p ∈ nuclei, max p.2 0

lemma attractingCharge_nonneg (nuclei : Finset (Space 3 × ℝ)) : 0 ≤ attractingCharge nuclei :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

/-- The potential is bounded below by the attraction alone, with each charge replaced by its
positive part. -/
lemma neg_attraction_le_potential (nuclei : Finset (Space 3 × ℝ)) (x : Space (3 * N)) :
    -∑ i : Fin N, ∑ p ∈ nuclei, max p.2 0 / ‖electronPos x i - p.1‖
      ≤ molecularCoulombPotential nuclei x := by
  unfold molecularCoulombPotential
  have h1 : ∑ i : Fin N, ∑ p ∈ nuclei, p.2 / ‖electronPos x i - p.1‖
      ≤ ∑ i : Fin N, ∑ p ∈ nuclei, max p.2 0 / ‖electronPos x i - p.1‖ :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun p _ =>
      div_le_div_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have h2 : 0 ≤ ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
      1 / ‖electronPos x i - electronPos x j‖ :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      div_nonneg zero_le_one (norm_nonneg _)
  linarith

/-- The potential energy of a Schwartz function is `∫ V |f|²`. -/
lemma re_inner_potentialOperator {d : ℕ} (Q : SpaceDQuantumSystem d) (f : 𝓢(Space d, ℂ))
    (h : schwartzIncl volume f ∈ Q.potentialOperator.domain) :
    (inner ℂ (schwartzIncl volume f) (Q.potentialOperator ⟨_, h⟩)).re
      = ∫ x, Q.potential x * ‖f x‖ ^ 2 := by
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun x => inner ℂ ((schwartzIncl volume f : SpaceDHilbertSpace d) x)
      ((Q.potentialOperator ⟨_, h⟩ : SpaceDHilbertSpace d) x))
      =ᵐ[volume] fun x => ((Q.potential x * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [mulOperator_apply_ae (μ := volume) (f := Complex.ofReal ∘ Q.potential)
      ⟨schwartzIncl volume f, h⟩, SchwartzMap.coeFn_toLp f (p := 2) (by norm_num) volume] with x h1 h2
    have h1' : (Q.potentialOperator ⟨_, h⟩ : SpaceDHilbertSpace d) x
        = (Q.potential x : ℂ) * f x := by
      refine h1.trans ?_
      show (Q.potential x : ℂ) * (schwartzIncl volume f : SpaceDHilbertSpace d) x = _
      rw [show (schwartzIncl volume f : SpaceDHilbertSpace d) x = f x from h2]
    rw [h1', show (schwartzIncl volume f : SpaceDHilbertSpace d) x = f x from h2,
      RCLike.inner_apply, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  rw [integral_congr_ae hae, integral_complex_ofReal, Complex.ofReal_re]

/-- The potential energy is at least minus the attraction energy. -/
lemma neg_attraction_integral_le (nuclei : Finset (Space 3 × ℝ)) (f : 𝓢(Space (3 * N), ℂ)) :
    -∑ i : Fin N, ∑ p ∈ nuclei, max p.2 0 * ∫ x, ‖f x‖ ^ 2 / ‖electronPos x i - p.1‖
      ≤ ∫ x, molecularCoulombPotential nuclei x * ‖f x‖ ^ 2 := by
  have hip : ∀ (i : Fin N) (p : Space 3 × ℝ),
      Integrable (fun x => max p.2 0 * (‖f x‖ ^ 2 / ‖electronPos x i - p.1‖)) :=
    fun i p => (integrable_attraction i p.1 f).const_mul _
  have hI : Integrable (fun x => -∑ i : Fin N, ∑ p ∈ nuclei,
      max p.2 0 * (‖f x‖ ^ 2 / ‖electronPos x i - p.1‖)) :=
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun p _ => hip i p).neg
  have hE : ∫ x, -∑ i : Fin N, ∑ p ∈ nuclei,
      max p.2 0 * (‖f x‖ ^ 2 / ‖electronPos x i - p.1‖)
      = -∑ i : Fin N, ∑ p ∈ nuclei, max p.2 0 * ∫ x, ‖f x‖ ^ 2 / ‖electronPos x i - p.1‖ := by
    rw [integral_neg, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun p _ => hip i p]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun p _ => hip i p]
    exact Finset.sum_congr rfl fun p _ => integral_const_mul _ _
  have hpt : ∀ x, -∑ i : Fin N, ∑ p ∈ nuclei,
      max p.2 0 * (‖f x‖ ^ 2 / ‖electronPos x i - p.1‖)
      ≤ molecularCoulombPotential nuclei x * ‖f x‖ ^ 2 := by
    intro x
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right (neg_attraction_le_potential nuclei x) (sq_nonneg ‖f x‖))
    rw [neg_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [← hE]
  by_cases hint : Integrable (fun x => molecularCoulombPotential nuclei x * ‖f x‖ ^ 2)
  · exact integral_mono hI hint hpt
  · rw [integral_undef hint]
    exact integral_nonpos fun x => neg_nonpos.2 <| Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun p _ => mul_nonneg (le_max_right _ _)
        (div_nonneg (sq_nonneg _) (norm_nonneg _))

/-- **The energy form on Schwartz functions.** For a system whose potential is the molecular
Coulomb potential, `re ⟨f, H f⟩ ≥ -(N Z² m / (2 ℏ²)) ‖f‖²`, with `Z` the total attracting
charge. -/
theorem schwartz_energy_ge (Q : SpaceDQuantumSystem (3 * N)) (nuclei : Finset (Space 3 × ℝ))
    (hQ : Q.potential = molecularCoulombPotential nuclei) (f : 𝓢(Space (3 * N), ℂ))
    (h : schwartzIncl volume f ∈ Q.hamiltonianOperator.domain) :
    -((N : ℝ) * attractingCharge nuclei ^ 2 * Q.m / (2 * (Constants.ℏ : ℝ) ^ 2))
        * ‖schwartzIncl volume f‖ ^ 2
      ≤ (inner ℂ (schwartzIncl volume f) (Q.hamiltonianOperator ⟨_, h⟩)).re := by
  have hH : Q.hamiltonianOperator ⟨_, h⟩ =
      kineticOperator (Q := Q) ⟨_, Q.schwartzIncl_mem_kineticOperator_domain f⟩ +
        Q.potentialOperator ⟨_, h.2⟩ := rfl
  set D : Fin (3 * N) → ℝ := fun k => ∫ x, ‖fderiv ℝ f x (Space.basis k)‖ ^ 2 with hDdef
  have hD : ∀ k, ‖schwartzIncl volume (LineDeriv.lineDerivOp (Space.basis (d := 3 * N) k) f)‖ ^ 2
      = D k := fun k => by
    rw [norm_schwartzIncl_sq]
    exact integral_congr_ae (ae_of_all _ fun x => by
      show ‖_‖ ^ 2 = ‖_‖ ^ 2
      rw [fderiv_basis_eq_lineDerivOp])
  have hD0 : ∀ k, 0 ≤ D k := fun k => integral_nonneg fun x => sq_nonneg _
  rw [hH, inner_add_right, Complex.add_re, Q.re_inner_kineticOperator f,
    re_inner_potentialOperator, hQ, norm_schwartzIncl_sq]
  simp_rw [hD]
  set F := ∫ x, ‖f x‖ ^ 2
  set S := ∑ k, D k
  set P := ∫ x, molecularCoulombPotential nuclei x * ‖f x‖ ^ 2
  set Z := attractingCharge nuclei with hZ
  have hF0 : 0 ≤ F := integral_nonneg fun x => sq_nonneg _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => hD0 k
  have hZ0 : 0 ≤ Z := attractingCharge_nonneg nuclei
  have hES : ∑ i : Fin N, ∑ j : Fin 3, D (eidx i j) ≤ S := by
    calc ∑ i : Fin N, ∑ j : Fin 3, D (eidx i j)
        = ∑ q : Fin N × Fin 3, D (eidx q.1 q.2) := (Fintype.sum_prod_type' _).symm
      _ = ∑ k ∈ Finset.univ.image (fun q : Fin N × Fin 3 => eidx q.1 q.2), D k :=
          (Finset.sum_image fun q _ q' _ hq => eidx_injective2 hq).symm
      _ ≤ S := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hD0 k
  have key : ∀ c : ℝ, 0 < c → -(Z * ((N : ℝ) * F + c ^ 2 * S) / (2 * c)) ≤ P := by
    intro c hc
    have h1 : ∑ i : Fin N, ∑ p ∈ nuclei,
        max p.2 0 * ∫ x, ‖f x‖ ^ 2 / ‖electronPos x i - p.1‖
        ≤ ∑ i : Fin N, ∑ p ∈ nuclei,
          max p.2 0 * ((F + c ^ 2 * ∑ j : Fin 3, D (eidx i j)) / (2 * c)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun p _ =>
        mul_le_mul_of_nonneg_left (by
          rw [le_div_iff₀ (by positivity)]
          linarith [attraction_le i p.1 f hc]) (le_max_right _ _)
    have h2 : ∑ i : Fin N, ∑ p ∈ nuclei,
          max p.2 0 * ((F + c ^ 2 * ∑ j : Fin 3, D (eidx i j)) / (2 * c))
        = Z * ((N : ℝ) * F + c ^ 2 * ∑ i : Fin N, ∑ j : Fin 3, D (eidx i j)) / (2 * c) := by
      simp_rw [← Finset.sum_mul]
      rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hZ, attractingCharge,
        mul_div_assoc]
    have h3 : Z * ((N : ℝ) * F + c ^ 2 * ∑ i : Fin N, ∑ j : Fin 3, D (eidx i j)) / (2 * c)
        ≤ Z * ((N : ℝ) * F + c ^ 2 * S) / (2 * c) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg c]) hZ0) (by positivity)
    linarith [neg_attraction_integral_le nuclei f]
  have hm := Q.m_pos
  have hℏ : 0 < (Constants.ℏ : ℝ) := Constants.ℏ_pos
  rcases hZ0.eq_or_lt with hz | hz
  · have hP := key 1 one_pos
    rw [← hz] at hP ⊢
    have hK : 0 ≤ (Constants.ℏ : ℝ) ^ 2 / (2 * Q.m) * S := by positivity
    have e0 : -((N : ℝ) * (0 : ℝ) ^ 2 * Q.m / (2 * (Constants.ℏ : ℝ) ^ 2)) * F = 0 := by ring
    have e1 : -((0 : ℝ) * ((N : ℝ) * F + 1 ^ 2 * S) / (2 * 1)) = 0 := by ring
    rw [e1] at hP
    rw [e0]; linarith
  · have hc : 0 < (Constants.ℏ : ℝ) ^ 2 / (Q.m * Z) := by positivity
    have := key _ hc
    have e : Z * ((N : ℝ) * F + ((Constants.ℏ : ℝ) ^ 2 / (Q.m * Z)) ^ 2 * S)
          / (2 * ((Constants.ℏ : ℝ) ^ 2 / (Q.m * Z)))
        = (N : ℝ) * Z ^ 2 * Q.m / (2 * (Constants.ℏ : ℝ) ^ 2) * F
          + (Constants.ℏ : ℝ) ^ 2 / (2 * Q.m) * S := by
      field_simp
    rw [e] at this
    linarith

end Form

/-! ### The explicit bound on the closure, on the antisymmetric subspace, and for helium -/

section Explicit
open QM.Schrodinger QuantumMechanics.SpaceDHilbertSpace QuantumMechanics.SpaceDQuantumSystem
open LinearPMap Filter Topology
variable (N : ℕ) (m : ℝ) (hm : 0 < m) (nuclei : Finset (Space 3 × ℝ))

/-- The explicit energy bound `N Z² m / (2 ℏ²)`: `N` electrons, total attracting charge `Z`,
electron mass `m`, unit Coulomb couplings. -/
noncomputable def coulombEnergyBound : ℝ :=
  (N : ℝ) * attractingCharge nuclei ^ 2 * m / (2 * (Constants.ℏ : ℝ) ^ 2)

/-- The explicit bound on the Schwartz core of the molecular Hamiltonian. -/
theorem molecularHamiltonian_energy_ge
    (x : (molecularSystem N m hm nuclei).hamiltonianOperator.domain) :
    -coulombEnergyBound N m nuclei * ‖(x : SpaceDHilbertSpace (3 * N))‖ ^ 2
      ≤ (inner ℂ ((molecularSystem N m hm nuclei).hamiltonianOperator x)
          (x : SpaceDHilbertSpace (3 * N))).re := by
  have hx : (x : SpaceDHilbertSpace (3 * N)) ∈ SchwartzSubmodule (3 * N) := by
    rw [← kineticOperator_domain (Q := molecularSystem N m hm nuclei)]; exact x.2.1
  obtain ⟨f, hf⟩ := hx
  have hx2 : schwartzIncl volume f ∈ (molecularSystem N m hm nuclei).hamiltonianOperator.domain :=
    hf ▸ x.2
  have ex : x = ⟨schwartzIncl volume f, hx2⟩ := by ext1; exact hf.symm
  rw [ex, ← inner_conj_symm, Complex.conj_re]
  exact schwartz_energy_ge (molecularSystem N m hm nuclei) nuclei rfl f hx2

/-- **The molecular Hamiltonian is bounded below by `-N Z² m / (2 ℏ²)`** on the domain of its
closure. -/
theorem molecularHamiltonian_closure_energy_ge
    (ψ : (molecularSystem N m hm nuclei).hamiltonianOperator.closure.domain) :
    -coulombEnergyBound N m nuclei * ‖(ψ : SpaceDHilbertSpace (3 * N))‖ ^ 2
      ≤ (inner ℂ ((molecularSystem N m hm nuclei).hamiltonianOperator.closure ψ)
          (ψ : SpaceDHilbertSpace (3 * N))).re := by
  have hcl : (molecularSystem N m hm nuclei).hamiltonianOperator.IsClosable := (molecularHamiltonian_isEssentiallySelfAdjoint N m hm nuclei).isClosable
  obtain ⟨u, h1, h2⟩ := (mem_graph_closure_iff hcl).mp
    ((mem_graph_iff _).mpr ⟨ψ, rfl, rfl⟩ :
      ((ψ : SpaceDHilbertSpace (3 * N)), (molecularSystem N m hm nuclei).hamiltonianOperator.closure ψ) ∈ _)
  have hl : Tendsto (fun n => -coulombEnergyBound N m nuclei *
      ‖(u n : SpaceDHilbertSpace (3 * N))‖ ^ 2) atTop
      (𝓝 (-coulombEnergyBound N m nuclei * ‖(ψ : SpaceDHilbertSpace (3 * N))‖ ^ 2)) :=
    ((h1.norm).pow 2).const_mul _
  have hr : Tendsto (fun n => (inner ℂ ((molecularSystem N m hm nuclei).hamiltonianOperator (u n)) (u n : SpaceDHilbertSpace (3 * N))).re) atTop
      (𝓝 (inner ℂ ((molecularSystem N m hm nuclei).hamiltonianOperator.closure ψ) (ψ : SpaceDHilbertSpace (3 * N))).re) :=
    (Complex.continuous_re.tendsto _).comp (h2.inner h1)
  exact le_of_tendsto_of_tendsto' hl hr fun n => molecularHamiltonian_energy_ge N m hm nuclei (u n)

/-- The same bound for antisymmetric states with spin. -/
theorem antisymmetricHamiltonianClosed_energy_ge
    (Ψ : (antisymmetricHamiltonianClosed N m hm nuclei).domain) :
    -coulombEnergyBound N m nuclei * ‖(Ψ : antisymmetricSubspace N)‖ ^ 2
      ≤ (inner ℂ (antisymmetricHamiltonianClosed N m hm nuclei Ψ)
          (Ψ : antisymmetricSubspace N)).re :=
  antisymmetricHamiltonianClosed_lowerBound N m hm nuclei
    (molecularHamiltonian_closure_energy_ge N m hm nuclei) Ψ

/-- **Explicit lower bound on the ground-state energy**: `E₀ ≥ -N Z² m / (2 ℏ²)`. -/
theorem neg_coulombEnergyBound_le_groundStateEnergy :
    -coulombEnergyBound N m nuclei ≤ groundStateEnergy N m hm nuclei :=
  le_csInf (energyExpectations_nonempty N m hm nuclei)
    (mem_lowerBounds_realNumericalRange (antisymmetricHamiltonianClosed_energy_ge N m hm nuclei))

/-- The spectrum of the antisymmetric Hamiltonian lies in `[-N Z² m / (2 ℏ²), ∞)`. -/
theorem antisymmetricHamiltonianClosed_spectrum_subset_explicit :
    spectrum (antisymmetricHamiltonianClosed N m hm nuclei)
      ⊆ Complex.ofReal '' Set.Ici (-coulombEnergyBound N m nuclei) :=
  spectrum_subset_Ici_of_lowerBound (antisymmetricHamiltonianClosed_isSelfAdjoint N m hm nuclei)
    (antisymmetricHamiltonianClosed_energy_ge N m hm nuclei)

/-- **An atom**: one nucleus of charge `Z ≥ 0` and `N` electrons has `E₀ ≥ -N Z² m / (2 ℏ²)`,
that is `-N Z² / 2` Hartree. -/
theorem atom_groundStateEnergy_ge (R : Space 3) {Z : ℝ} (hZ : 0 ≤ Z) :
    -((N : ℝ) * Z ^ 2 * m / (2 * (Constants.ℏ : ℝ) ^ 2)) ≤ groundStateEnergy N m hm {(R, Z)} := by
  have h := neg_coulombEnergyBound_le_groundStateEnergy N m hm {(R, Z)}
  simpa [coulombEnergyBound, attractingCharge, max_eq_left hZ] using h

/-- **Helium**: two electrons and a nucleus of charge `2` have `E₀ ≥ -4 m / ℏ²`, that is
`-4` Hartree. -/
theorem helium_groundStateEnergy_ge (R : Space 3) :
    -(4 * m / (Constants.ℏ : ℝ) ^ 2) ≤ groundStateEnergy 2 m hm {(R, 2)} := by
  have h := atom_groundStateEnergy_ge 2 m hm R (Z := 2) (by norm_num)
  refine le_trans (le_of_eq ?_) h
  push_cast; ring

end Explicit

end SKEFTHawking.DFT
