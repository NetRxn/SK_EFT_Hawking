import SKEFTHawking.MolecularHamiltonianCore
import SKEFTHawking.SymmetrySectorSelfAdjoint

/-!
# The molecular Hamiltonian on the spin-half, antisymmetric electron space

`molecularHamiltonian_isEssentiallySelfAdjoint` concerns spinless distinguishable particles on
`L²(ℝ^{3N})`. This module carries it to the Hilbert space of `N` electrons.

## Inputs (proved elsewhere)

* `molecularHamiltonian_isEssentiallySelfAdjoint` (`MolecularHamiltonianCore`).
* `isEssentiallySelfAdjoint_copies`, `isEssentiallySelfAdjoint_restrictTo_signSubspace`
  (`SymmetrySectorSelfAdjoint`).
* `momentumSq_schwartz_eq_fourierMultiplier`: `∑ pᵢ²` is `(2πℏ)²` times the Fourier multiplier
  `‖ξ‖²`.

## Modelling choices (not derived)

* The Hamiltonian is spin-independent: it acts as `hamiltonianOperator ⊗ 1`. No spin–orbit or
  magnetic term is present.
* `ElectronSpace N` realises `L²(ℝ^{3N}) ⊗ (ℂ²)^{⊗N}` as families of `L²` functions indexed by
  spin configurations `Fin N → Fin 2`, with the `ℓ²` norm over configurations. This is the tensor
  product written in the product spin basis; no isomorphism with a `TensorProduct` is stated.
* Electrons have equal mass and unit mutual repulsion, as fixed by `molecularSystem`. The kinetic
  term is `-(ℏ²/2m)Δ` with PhysLib's `ℏ`; every `m > 0` is covered.

## Not stated here

An isomorphism of `ElectronSpace N` with a `TensorProduct`; the identification of the domain of
the closed kinetic operator with the Sobolev space `H²` (see `MolecularSobolevDomain`); that `signProjector` is the orthogonal
projection onto the antisymmetric subspace.

## Derived here

* `momentumSq_schwartzComp`: the Laplacian commutes with linear isometries of configuration space.
* `molecularCoulombPotential_electronPerm`: the Coulomb potential is invariant under relabelling.
* `exchange`, `norm_exchange`, `exchange_inv_apply`: the symmetric group acts on
  `ElectronSpace N` by isometries with two-sided inverses, that is by unitaries.
* `spinHamiltonian_exchange`: the Hamiltonian commutes with that action, domain included.
* `spinHamiltonian_isEssentiallySelfAdjoint`: essential self-adjointness with spin.
* `antisymmetricHamiltonian_isEssentiallySelfAdjoint`: essential self-adjointness of the
  restriction to `antisymmetricSubspace N`, on the antisymmetric vectors of the domain.
* `spinHamiltonian_closure`, `antisymmetricHamiltonian_closure` and the two `mem_…_closure_domain_iff`
  statements: the closures and their domains, in terms of the closed kinetic operator.
* `antisymmetricSubspace_ne_bot`: the antisymmetric subspace is nonzero for every `N`.
-/

namespace SKEFTHawking.DFT
open MeasureTheory QuantumMechanics SchwartzMap
open scoped FourierTransform

section Isometry
variable {d : ℕ}

/-- Composition of a Schwartz function with a linear isometry of configuration space. -/
noncomputable def schwartzComp (R : Space d ≃ₗᵢ[ℝ] Space d) : 𝓢(Space d, ℂ) →L[ℂ] 𝓢(Space d, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ R.toContinuousLinearEquiv

@[simp] lemma schwartzComp_apply (R : Space d ≃ₗᵢ[ℝ] Space d) (f : 𝓢(Space d, ℂ)) (x : Space d) :
    schwartzComp R f x = f (R x) := rfl

lemma fourier_schwartzComp (R : Space d ≃ₗᵢ[ℝ] Space d) (f : 𝓢(Space d, ℂ)) :
    𝓕 (schwartzComp R f) = schwartzComp R (𝓕 f) := by
  ext ξ
  rw [schwartzComp_apply, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  exact Real.fourier_comp_linearIsometry R (f : Space d → ℂ) ξ

lemma fourierInv_schwartzComp (R : Space d ≃ₗᵢ[ℝ] Space d) (f : 𝓢(Space d, ℂ)) :
    𝓕⁻ (schwartzComp R f) = schwartzComp R (𝓕⁻ f) := by
  ext ξ
  rw [schwartzComp_apply, SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe]
  exact Real.fourierInv_comp_linearIsometry R (f : Space d → ℂ) ξ

lemma normSq_smul_schwartzComp (R : Space d ≃ₗᵢ[ℝ] Space d) (f : 𝓢(Space d, ℂ)) :
    SchwartzMap.smulLeftCLM ℂ (fun ξ : Space d => ((‖ξ‖ ^ 2 : ℝ) : ℂ)) (schwartzComp R f)
      = schwartzComp R (SchwartzMap.smulLeftCLM ℂ (fun ξ : Space d => ((‖ξ‖ ^ 2 : ℝ) : ℂ)) f) := by
  have hg : Function.HasTemperateGrowth (fun ξ : Space d => ((‖ξ‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.hasTemperateGrowth.comp (Function.hasTemperateGrowth_norm_sq (H := Space d))
  ext ξ
  rw [SchwartzMap.smulLeftCLM_apply_apply hg, schwartzComp_apply, schwartzComp_apply,
    SchwartzMap.smulLeftCLM_apply_apply hg, LinearIsometryEquiv.norm_map]

/-- The Laplacian commutes with linear isometries: `∑ pᵢ² (f ∘ R) = (∑ pᵢ² f) ∘ R`. -/
lemma momentumSq_schwartzComp (R : Space d ≃ₗᵢ[ℝ] Space d) (f : 𝓢(Space d, ℂ)) :
    (∑ i, momentumCLM i (momentumCLM i (schwartzComp R f)))
      = schwartzComp R (∑ i, momentumCLM i (momentumCLM i f)) := by
  rw [momentumSq_schwartz_eq_fourierMultiplier, momentumSq_schwartz_eq_fourierMultiplier,
    SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.fourierMultiplierCLM_apply,
    fourier_schwartzComp, normSq_smul_schwartzComp, fourierInv_schwartzComp, map_smul]

/-- The isometry `ψ ↦ ψ ∘ R` on `L²(Space d)` induced by a linear isometry `R`. -/
noncomputable def lpComp (R : Space d ≃ₗᵢ[ℝ] Space d) :
    SpaceDHilbertSpace d →L[ℂ] SpaceDHilbertSpace d :=
  LinearMap.mkContinuous
    { toFun := Lp.compMeasurePreserving R R.measurePreserving
      map_add' := map_add _
      map_smul' := by rintro c ⟨⟨_⟩, _⟩; rfl } 1
    (fun ψ => by simp)

lemma lpComp_ae (R : Space d ≃ₗᵢ[ℝ] Space d) (ψ : SpaceDHilbertSpace d) :
    lpComp R ψ =ᵐ[volume] ψ ∘ R :=
  Lp.coeFn_compMeasurePreserving ψ R.measurePreserving

lemma lpComp_schwartzIncl (R : Space d ≃ₗᵢ[ℝ] Space d) (f : 𝓢(Space d, ℂ)) :
    lpComp R (SpaceDHilbertSpace.schwartzIncl volume f)
      = SpaceDHilbertSpace.schwartzIncl volume (schwartzComp R f) := by
  apply Lp.ext
  have h1 : (SpaceDHilbertSpace.schwartzIncl volume f : Space d → ℂ) =ᵐ[volume] f :=
    SchwartzMap.coeFn_toLp f (p := 2) (by norm_num) volume
  have h2 : (SpaceDHilbertSpace.schwartzIncl volume (schwartzComp R f) : Space d → ℂ)
      =ᵐ[volume] schwartzComp R f := SchwartzMap.coeFn_toLp _ (p := 2) (by norm_num) volume
  refine (lpComp_ae R _).trans (Filter.EventuallyEq.trans ?_ h2.symm)
  exact R.measurePreserving.quasiMeasurePreserving.ae_eq_comp h1

lemma lpComp_mem_schwartzSubmodule (R : Space d ≃ₗᵢ[ℝ] Space d) {ψ : SpaceDHilbertSpace d}
    (hψ : ψ ∈ SpaceDHilbertSpace.SchwartzSubmodule d) :
    lpComp R ψ ∈ SpaceDHilbertSpace.SchwartzSubmodule d := by
  obtain ⟨f, rfl⟩ := hψ
  exact ⟨schwartzComp R f, (lpComp_schwartzIncl R f).symm⟩

open SpaceDHilbertSpace in
/-- The momentum-square operator commutes with `lpComp R` on the Schwartz core. -/
lemma momentumSqOperator_lpComp (R : Space d ≃ₗᵢ[ℝ] Space d)
    (ψ : (momentumSqOperator (d := d)).domain)
    (h : lpComp R ψ ∈ (momentumSqOperator (d := d)).domain) :
    momentumSqOperator ⟨lpComp R ψ, h⟩ = lpComp R (momentumSqOperator ψ) := by
  obtain ⟨ψ, hψ⟩ := ψ
  obtain ⟨f, rfl⟩ := momentumSqOperator_domain_eq (d := d) ▸ hψ
  have e1 : ∀ (g : 𝓢(Space d, ℂ)) (hg : schwartzIncl volume g ∈ (momentumSqOperator (d := d)).domain),
      momentumSqOperator ⟨schwartzIncl volume g, hg⟩
        = schwartzIncl volume (∑ i, momentumCLM i (momentumCLM i g)) := fun g hg => by
    have := momentumSqOperator_apply_eq g
      (by rw [SchwartzSubmodule.schwartzEquiv_apply_coe]; exact hg)
    simpa only [SchwartzSubmodule.schwartzEquiv_apply_coe] using this
  have h' : schwartzIncl volume (schwartzComp R f) ∈ (momentumSqOperator (d := d)).domain := by
    rw [← lpComp_schwartzIncl]; exact h
  have e2 : (⟨lpComp R (schwartzIncl volume f), h⟩ : (momentumSqOperator (d := d)).domain)
      = ⟨schwartzIncl volume (schwartzComp R f), h'⟩ := Subtype.ext (lpComp_schwartzIncl R f)
  show momentumSqOperator ⟨lpComp R (schwartzIncl volume f), h⟩
    = lpComp R (momentumSqOperator ⟨schwartzIncl volume f, hψ⟩)
  rw [e2, e1, e1, momentumSq_schwartzComp, lpComp_schwartzIncl]

open SpaceDHilbertSpace in
/-- Multiplication by an `R`-invariant function commutes with `lpComp R`, domain included. -/
lemma mulOperator_lpComp (R : Space d ≃ₗᵢ[ℝ] Space d) {V : Space d → ℂ}
    (hV : ∀ x, V (R x) = V x) (ψ : (mulOperator volume V).domain) :
    ∃ h : lpComp R ψ ∈ (mulOperator volume V).domain,
      mulOperator volume V ⟨lpComp R ψ, h⟩ = lpComp R (mulOperator volume V ψ) := by
  have hmp := R.measurePreserving
  have hae : V • ⇑(lpComp R (ψ : SpaceDHilbertSpace d)) =ᵐ[volume] (V • ⇑(ψ : SpaceDHilbertSpace d)) ∘ R := by
    filter_upwards [lpComp_ae R ψ] with x hx
    simp [hx, hV x]
  have hmem : lpComp R ψ ∈ (mulOperator volume V).domain := by
    rw [mem_mulOperator_domain_iff]
    exact (MemLp.comp_measurePreserving (mem_mulOperator_domain_iff.mp ψ.2) hmp).ae_eq hae.symm
  refine ⟨hmem, Lp.ext ?_⟩
  refine (mulOperator_apply_ae ⟨_, hmem⟩).trans (hae.trans ?_)
  refine Filter.EventuallyEq.trans ?_ (lpComp_ae R _).symm
  exact hmp.quasiMeasurePreserving.ae_eq_comp (mulOperator_apply_ae ψ).symm

/-- A potential invariant under `R` gives a Hamiltonian commuting with `lpComp R` on its domain
(the Schwartz core intersected with the domain of the potential). -/
lemma hamiltonianOperator_lpComp (Q : SpaceDQuantumSystem d) (R : Space d ≃ₗᵢ[ℝ] Space d)
    (hV : ∀ x, Q.potential (R x) = Q.potential x) (ψ : Q.hamiltonianOperator.domain) :
    ∃ h : lpComp R ψ ∈ Q.hamiltonianOperator.domain,
      Q.hamiltonianOperator ⟨lpComp R ψ, h⟩ = lpComp R (Q.hamiltonianOperator ψ) := by
  obtain ⟨ψ, hk, hp⟩ := ψ
  have hk' : lpComp R ψ ∈ (momentumSqOperator (d := d)).domain := by
    rw [momentumSqOperator_domain_eq]
    exact lpComp_mem_schwartzSubmodule R (momentumSqOperator_domain_eq (d := d) ▸ hk)
  obtain ⟨hp', hpe⟩ := mulOperator_lpComp R (V := Complex.ofReal ∘ Q.potential)
    (fun x => by simp [hV x]) ⟨ψ, hp⟩
  refine ⟨⟨hk', hp'⟩, ?_⟩
  have e1 : Q.hamiltonianOperator ⟨lpComp R ψ, ⟨hk', hp'⟩⟩
      = (Complex.ofReal (2 * Q.m)⁻¹) • momentumSqOperator ⟨lpComp R ψ, hk'⟩
        + Q.potentialOperator ⟨lpComp R ψ, hp'⟩ := rfl
  have e2 : Q.hamiltonianOperator ⟨ψ, ⟨hk, hp⟩⟩
      = (Complex.ofReal (2 * Q.m)⁻¹) • momentumSqOperator ⟨ψ, hk⟩
        + Q.potentialOperator ⟨ψ, hp⟩ := rfl
  rw [e1, e2, map_add, map_smul, momentumSqOperator_lpComp R ⟨ψ, hk⟩ hk']
  congr 1

end Isometry

/-! ### Permuting electrons -/

section Permutation
variable {d : ℕ}

/-- The isometry of `Space d` that permutes coordinates: `(coordPerm π x) k = x (π k)`. -/
noncomputable def coordPerm (π : Equiv.Perm (Fin d)) : Space d ≃ₗᵢ[ℝ] Space d where
  toFun x := ⟨fun k => x.val (π k)⟩
  invFun x := ⟨fun k => x.val (π.symm k)⟩
  left_inv x := Space.eq_of_val (by funext k; simp)
  right_inv x := Space.eq_of_val (by funext k; simp)
  map_add' x y := Space.eq_of_val (by funext k; simp)
  map_smul' c x := Space.eq_of_val (by funext k; simp)
  norm_map' x := by
    rw [Space.norm_eq, Space.norm_eq]
    congr 1
    exact Equiv.sum_comp π (fun k => (x k) ^ 2)

@[simp] lemma coordPerm_val (π : Equiv.Perm (Fin d)) (x : Space d) (k : Fin d) :
    (coordPerm π x).val k = x.val (π k) := rfl

variable {N : ℕ}

/-- The permutation of the `3N` coordinates that moves electron `i`'s block to electron `σ i`'s. -/
def blockPerm (σ : Equiv.Perm (Fin N)) : Equiv.Perm (Fin (3 * N)) where
  toFun k := ⟨3 * (σ ⟨k / 3, by omega⟩ : ℕ) + k % 3, by
    have := (σ ⟨k / 3, by omega⟩).2; omega⟩
  invFun k := ⟨3 * (σ.symm ⟨k / 3, by omega⟩ : ℕ) + k % 3, by
    have := (σ.symm ⟨k / 3, by omega⟩).2; omega⟩
  left_inv k := by
    have h : (⟨(3 * (σ ⟨k / 3, by omega⟩ : ℕ) + k % 3) / 3, by
        have := (σ ⟨k / 3, by omega⟩).2; omega⟩ : Fin N) = σ ⟨k / 3, by omega⟩ :=
      Fin.ext (by simp only; omega)
    apply Fin.ext
    simp only [h, Equiv.symm_apply_apply]
    omega
  right_inv k := by
    have h : (⟨(3 * (σ.symm ⟨k / 3, by omega⟩ : ℕ) + k % 3) / 3, by
        have := (σ.symm ⟨k / 3, by omega⟩).2; omega⟩ : Fin N) = σ.symm ⟨k / 3, by omega⟩ :=
      Fin.ext (by simp only; omega)
    apply Fin.ext
    simp only [h, Equiv.apply_symm_apply]
    omega

lemma blockPerm_apply_block (σ : Equiv.Perm (Fin N)) (i : Fin N) (j : Fin 3) :
    blockPerm σ ⟨3 * (i : ℕ) + (j : ℕ), by have := i.2; have := j.2; omega⟩
      = ⟨3 * (σ i : ℕ) + (j : ℕ), by have := (σ i).2; have := j.2; omega⟩ := by
  have h : (⟨(3 * (i : ℕ) + (j : ℕ)) / 3, by have := i.2; have := j.2; omega⟩ : Fin N) = i :=
    Fin.ext (by have := j.2; simp only; omega)
  apply Fin.ext
  simp only [blockPerm, Equiv.coe_fn_mk, h]
  have := j.2
  omega

/-- The isometry of configuration space relabelling electrons: electron `i` of the image is
electron `σ i` of the argument. -/
noncomputable def electronPerm (σ : Equiv.Perm (Fin N)) : Space (3 * N) ≃ₗᵢ[ℝ] Space (3 * N) :=
  coordPerm (blockPerm σ)

lemma electronPos_electronPerm (σ : Equiv.Perm (Fin N)) (x : Space (3 * N)) (i : Fin N) :
    electronPos (electronPerm σ x) i = electronPos x (σ i) := by
  apply Space.eq_of_val
  funext j
  simp only [electronPos, electronPerm, coordPerm_val, blockPerm_apply_block]

lemma electronPerm_mul (σ τ : Equiv.Perm (Fin N)) (x : Space (3 * N)) :
    electronPerm (σ * τ) x = electronPerm τ (electronPerm σ x) := by
  apply Space.eq_of_val
  funext k
  simp only [electronPerm, coordPerm_val]
  congr 1
  have h : (⟨(3 * (τ ⟨k / 3, by omega⟩ : ℕ) + k % 3) / 3, by
      have := (τ ⟨k / 3, by omega⟩).2; omega⟩ : Fin N) = τ ⟨k / 3, by omega⟩ :=
    Fin.ext (by simp only; omega)
  apply Fin.ext
  simp only [blockPerm, Equiv.coe_fn_mk, h, Equiv.Perm.coe_mul, Function.comp_apply]
  omega

/-- A sum over ordered pairs `i < j` of a symmetric function is invariant under relabelling. -/
lemma sum_lt_perm {f : Fin N → Fin N → ℝ} (hf : ∀ i j, f i j = f j i) (σ : Equiv.Perm (Fin N)) :
    ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), f (σ i) (σ j)
      = ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), f i j := by
  have key : ∀ g : Fin N → Fin N → ℝ, (∀ i j, g i j = g j i) →
      2 * ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), g i j = (∑ i, ∑ j, g i j) - ∑ i, g i i := by
    intro g hg
    have hsplit : ∀ i, ∑ j, g i j = (∑ j ∈ Finset.univ.filter (i < ·), g i j)
        + (∑ j ∈ Finset.univ.filter (· < i), g i j) + g i i := by
      intro i
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (i < ·) (fun j => g i j)]
      rw [add_assoc]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun j => ¬ i < j)) (· < i)
        (fun j => g i j)]
      congr 1
      · exact Finset.sum_congr (by ext j; simp; omega) fun _ _ => rfl
      · have : (Finset.univ.filter (fun j => ¬ i < j)).filter (fun j => ¬ j < i) = {i} := by
          ext j; simp; omega
        rw [this, Finset.sum_singleton]
    have hswap : ∑ i, ∑ j ∈ Finset.univ.filter (· < i), g i j
        = ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), g i j := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij' (fun p _ => ⟨p.2, p.1⟩) (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
      all_goals simp [hg]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hswap]
    ring
  have h1 := key (fun i j => f (σ i) (σ j)) (fun i j => hf _ _)
  have h2 := key f hf
  have e1 : ∑ i, ∑ j, f (σ i) (σ j) = ∑ i, ∑ j, f i j := by
    rw [← Equiv.sum_comp σ (fun i => ∑ j, f i j)]
    exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (fun j => f (σ i) j)
  have e2 : ∑ i, f (σ i) (σ i) = ∑ i, f i i := Equiv.sum_comp σ (fun i => f i i)
  rw [e1, e2] at h1
  linarith

/-- The molecular Coulomb potential does not depend on the labelling of the electrons. -/
lemma molecularCoulombPotential_electronPerm (nuclei : Finset (Space 3 × ℝ))
    (σ : Equiv.Perm (Fin N)) (x : Space (3 * N)) :
    molecularCoulombPotential nuclei (electronPerm σ x) = molecularCoulombPotential nuclei x := by
  unfold molecularCoulombPotential
  simp only [electronPos_electronPerm]
  congr 1
  · congr 1
    exact Equiv.sum_comp σ (fun i => ∑ p ∈ nuclei, p.2 / ‖electronPos x i - p.1‖)
  · exact sum_lt_perm (f := fun i j => 1 / ‖electronPos x i - electronPos x j‖)
      (fun i j => by rw [norm_sub_rev]) σ

end Permutation

/-! ### The spin-half electron space and its antisymmetric subspace -/

section ElectronSpace
variable {N : ℕ}

lemma lpComp_electronPerm_mul (σ τ : Equiv.Perm (Fin N)) (ψ : SpaceDHilbertSpace (3 * N)) :
    lpComp (electronPerm (σ * τ)) ψ = lpComp (electronPerm σ) (lpComp (electronPerm τ) ψ) := by
  apply Lp.ext
  refine (lpComp_ae _ ψ).trans (Filter.EventuallyEq.trans ?_ (lpComp_ae _ _).symm)
  have h := (electronPerm σ).measurePreserving.quasiMeasurePreserving.ae_eq_comp
    (lpComp_ae (electronPerm τ) ψ)
  refine Filter.EventuallyEq.trans ?_ h.symm
  exact Filter.Eventually.of_forall fun x => by simp [electronPerm_mul]

lemma lpComp_electronPerm_one (ψ : SpaceDHilbertSpace (3 * N)) :
    lpComp (electronPerm (1 : Equiv.Perm (Fin N))) ψ = ψ := by
  apply Lp.ext
  refine (lpComp_ae _ ψ).trans (Filter.Eventually.of_forall fun x => ?_)
  have : electronPerm (1 : Equiv.Perm (Fin N)) x = x := by
    apply Space.eq_of_val
    funext k
    simp only [electronPerm, coordPerm_val]
    congr 1
    apply Fin.ext
    simp only [blockPerm, Equiv.coe_fn_mk, Equiv.Perm.coe_one, id_eq]
    omega
  simp [this]

/-- The Hilbert space of `N` spin-half electrons: square-integrable functions of the `3N`
position coordinates with one component for each spin configuration `s : Fin N → Fin 2`,
that is `L²(ℝ^{3N}) ⊗ (ℂ²)^{⊗N}`. -/
abbrev ElectronSpace (N : ℕ) : Type :=
  PiLp 2 (fun _ : Fin N → Fin 2 => SpaceDHilbertSpace (3 * N))

/-- Relabelling the electrons, positions and spins together:
`(exchange σ Ψ) s = (Ψ (s ∘ σ)) ∘ electronPerm σ`. -/
noncomputable def exchangeCLM (σ : Equiv.Perm (Fin N)) : ElectronSpace N →L[ℂ] ElectronSpace N :=
  ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin N → Fin 2 => SpaceDHilbertSpace (3 * N))).symm :
      (∀ _ : Fin N → Fin 2, SpaceDHilbertSpace (3 * N)) →L[ℂ] ElectronSpace N) ∘L
    (ContinuousLinearMap.pi fun s : Fin N → Fin 2 =>
      lpComp (electronPerm σ) ∘L
        (ContinuousLinearMap.proj (R := ℂ)
          (φ := fun _ : Fin N → Fin 2 => SpaceDHilbertSpace (3 * N)) (s ∘ σ))) ∘L
    ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin N → Fin 2 => SpaceDHilbertSpace (3 * N))) :
      ElectronSpace N →L[ℂ] (∀ _ : Fin N → Fin 2, SpaceDHilbertSpace (3 * N)))

lemma exchangeCLM_apply (σ : Equiv.Perm (Fin N)) (Ψ : ElectronSpace N) (s : Fin N → Fin 2) :
    (exchangeCLM σ Ψ) s = lpComp (electronPerm σ) (Ψ (s ∘ σ)) := rfl

/-- The relabelling action of the symmetric group on the electron space. -/
noncomputable def exchange (N : ℕ) : Equiv.Perm (Fin N) →* (ElectronSpace N →L[ℂ] ElectronSpace N) where
  toFun := exchangeCLM
  map_one' := by
    ext Ψ s
    rw [exchangeCLM_apply, lpComp_electronPerm_one]
    rfl
  map_mul' σ τ := by
    ext Ψ s
    rw [exchangeCLM_apply, lpComp_electronPerm_mul]
    rfl

/-- The antisymmetric subspace: `Ψ` with `exchange σ Ψ = sign σ • Ψ` for every permutation `σ`. -/
noncomputable def antisymmetricSubspace (N : ℕ) : Submodule ℂ (ElectronSpace N) :=
  signSubspace (exchange N) Equiv.Perm.sign

lemma mem_antisymmetricSubspace_iff (Ψ : ElectronSpace N) :
    Ψ ∈ antisymmetricSubspace N ↔ ∀ (σ : Equiv.Perm (Fin N)) (s : Fin N → Fin 2),
      lpComp (electronPerm σ) (Ψ (s ∘ σ)) = ((Equiv.Perm.sign σ : ℤ) : ℂ) • Ψ s := by
  constructor
  · intro h σ s
    have := congrArg (fun Φ : ElectronSpace N => Φ s) (h σ)
    exact this
  · intro h σ
    exact PiLp.ext fun s => h σ s

end ElectronSpace

/-! ### The molecular Hamiltonian on the electron space -/

section Main
variable (N : ℕ) (m : ℝ) (hm : 0 < m) (nuclei : Finset (Space 3 × ℝ))

lemma norm_lpComp {d : ℕ} (R : Space d ≃ₗᵢ[ℝ] Space d) (ψ : SpaceDHilbertSpace d) :
    ‖lpComp R ψ‖ = ‖ψ‖ :=
  Lp.norm_compMeasurePreserving ψ R.measurePreserving

/-- The relabelling action is isometric. With `exchange_inv_apply` it is unitary. -/
lemma norm_exchange (σ : Equiv.Perm (Fin N)) (Ψ : ElectronSpace N) :
    ‖exchange N σ Ψ‖ = ‖Ψ‖ := by
  have h : ‖exchange N σ Ψ‖ ^ 2 = ‖Ψ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have : ∀ s : Fin N → Fin 2, ‖(exchange N σ Ψ) s‖ ^ 2 = ‖Ψ (s ∘ σ)‖ ^ 2 := fun s => by
      show ‖lpComp (electronPerm σ) (Ψ (s ∘ σ))‖ ^ 2 = _
      rw [norm_lpComp]
    simp_rw [this]
    exact Equiv.sum_comp (Equiv.arrowCongr σ.symm (Equiv.refl (Fin 2)))
      (fun s : Fin N → Fin 2 => ‖Ψ s‖ ^ 2)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- Relabelling by `σ⁻¹` undoes relabelling by `σ`, on either side. -/
lemma exchange_inv_apply (σ : Equiv.Perm (Fin N)) (Ψ : ElectronSpace N) :
    exchange N σ⁻¹ (exchange N σ Ψ) = Ψ ∧ exchange N σ (exchange N σ⁻¹ Ψ) = Ψ := by
  have h1 : exchange N σ⁻¹ * exchange N σ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have h2 : exchange N σ * exchange N σ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  exact ⟨congrArg (fun A : ElectronSpace N →L[ℂ] ElectronSpace N => A Ψ) h1,
    congrArg (fun A : ElectronSpace N →L[ℂ] ElectronSpace N => A Ψ) h2⟩

/-- The spin-independent molecular Hamiltonian on the spin-half electron space: PhysLib's
`hamiltonianOperator` of `molecularSystem` acting on each spin component, that is `H ⊗ 1`. Its
domain is the set of `Ψ` all of whose spin components are Schwartz functions
(`molecularHamiltonian_domain`). -/
noncomputable def spinHamiltonian : ElectronSpace N →ₗ.[ℂ] ElectronSpace N :=
  copies (Fin N → Fin 2) (molecularSystem N m hm nuclei).hamiltonianOperator

/-- **Spin.** The molecular Hamiltonian is essentially self-adjoint on
`L²(ℝ^{3N}) ⊗ (ℂ²)^{⊗N}`. -/
theorem spinHamiltonian_isEssentiallySelfAdjoint :
    (spinHamiltonian N m hm nuclei).IsEssentiallySelfAdjoint :=
  isEssentiallySelfAdjoint_copies (molecularHamiltonian_isEssentiallySelfAdjoint N m hm nuclei)

/-- Relabelling electrons maps the domain of the Hamiltonian into itself. -/
lemma exchange_mem_domain (σ : Equiv.Perm (Fin N)) (Ψ : ElectronSpace N)
    (hΨ : Ψ ∈ (spinHamiltonian N m hm nuclei).domain) :
    exchange N σ Ψ ∈ (spinHamiltonian N m hm nuclei).domain := fun s =>
  (hamiltonianOperator_lpComp (molecularSystem N m hm nuclei) (electronPerm σ)
    (molecularCoulombPotential_electronPerm nuclei σ) ⟨Ψ (s ∘ σ), hΨ (s ∘ σ)⟩).1

/-- **Permutation symmetry.** The Hamiltonian commutes with relabelling of the electrons. -/
lemma spinHamiltonian_exchange (σ : Equiv.Perm (Fin N))
    (Ψ : (spinHamiltonian N m hm nuclei).domain) :
    spinHamiltonian N m hm nuclei ⟨exchange N σ Ψ, exchange_mem_domain N m hm nuclei σ Ψ Ψ.2⟩
      = exchange N σ (spinHamiltonian N m hm nuclei Ψ) :=
  PiLp.ext fun s =>
    (hamiltonianOperator_lpComp (molecularSystem N m hm nuclei) (electronPerm σ)
      (molecularCoulombPotential_electronPerm nuclei σ) ⟨_, Ψ.2 (s ∘ σ)⟩).2

noncomputable instance : CompleteSpace (antisymmetricSubspace N) :=
  inferInstanceAs (CompleteSpace (signSubspace (exchange N) Equiv.Perm.sign))

/-- The molecular Hamiltonian of `N` electrons: the part of `spinHamiltonian` in the
antisymmetric subspace, with domain the antisymmetric `Ψ` in the domain of `spinHamiltonian`. -/
noncomputable def antisymmetricHamiltonian :
    antisymmetricSubspace N →ₗ.[ℂ] antisymmetricSubspace N :=
  restrictTo (spinHamiltonian N m hm nuclei) (antisymmetricSubspace N)
    (signSubspace_invariant (exchange N) Equiv.Perm.sign (exchange_mem_domain N m hm nuclei)
      (spinHamiltonian_exchange N m hm nuclei))

lemma mem_antisymmetricHamiltonian_domain_iff (Ψ : antisymmetricSubspace N) :
    Ψ ∈ (antisymmetricHamiltonian N m hm nuclei).domain
      ↔ (Ψ : ElectronSpace N) ∈ (spinHamiltonian N m hm nuclei).domain := Iff.rfl

lemma antisymmetricHamiltonian_apply_coe (Ψ : (antisymmetricHamiltonian N m hm nuclei).domain) :
    ((antisymmetricHamiltonian N m hm nuclei Ψ : antisymmetricSubspace N) : ElectronSpace N)
      = spinHamiltonian N m hm nuclei ⟨((Ψ : antisymmetricSubspace N) : ElectronSpace N), Ψ.2⟩ :=
  rfl

/-- **Antisymmetry.** The molecular Hamiltonian restricted to the antisymmetric subspace of
`L²(ℝ^{3N}) ⊗ (ℂ²)^{⊗N}` is essentially self-adjoint there. -/
theorem antisymmetricHamiltonian_isEssentiallySelfAdjoint :
    (antisymmetricHamiltonian N m hm nuclei).IsEssentiallySelfAdjoint :=
  isEssentiallySelfAdjoint_restrictTo_signSubspace
    (spinHamiltonian_isEssentiallySelfAdjoint N m hm nuclei) (exchange N) Equiv.Perm.sign
    (exchange_mem_domain N m hm nuclei) (spinHamiltonian_exchange N m hm nuclei) _

/-! ### Closures and domains on the electron space -/

/-- **Closure with spin.** The closure of the Hamiltonian on the electron space is the closed
spinless Hamiltonian acting on each spin component. -/
theorem spinHamiltonian_closure :
    (spinHamiltonian N m hm nuclei).closure
      = copies (Fin N → Fin 2) (molecularSystem N m hm nuclei).hamiltonianOperator.closure :=
  closure_copies (molecularHamiltonian_isEssentiallySelfAdjoint N m hm nuclei)

/-- **Domain with spin.** A vector is in the domain of the self-adjoint Hamiltonian on the
electron space exactly when each spin component is in the domain of the closed kinetic
operator. -/
theorem mem_spinHamiltonian_closure_domain_iff (Ψ : ElectronSpace N) :
    Ψ ∈ (spinHamiltonian N m hm nuclei).closure.domain
      ↔ ∀ s, Ψ s ∈ (molecularSystem N m hm nuclei).kineticOperator.closure.domain := by
  rw [spinHamiltonian_closure]
  show (∀ s, Ψ s ∈ (molecularSystem N m hm nuclei).hamiltonianOperator.closure.domain) ↔ _
  rw [molecularHamiltonian_closure_domain]

/-- Relabelling electrons preserves the domain of the closed Hamiltonian and commutes with it. -/
lemma spinHamiltonian_closure_exchange (σ : Equiv.Perm (Fin N))
    (Ψ : (spinHamiltonian N m hm nuclei).closure.domain) :
    ∃ h : exchange N σ Ψ ∈ (spinHamiltonian N m hm nuclei).closure.domain,
      (spinHamiltonian N m hm nuclei).closure ⟨exchange N σ Ψ, h⟩
        = exchange N σ ((spinHamiltonian N m hm nuclei).closure Ψ) :=
  closure_commute (spinHamiltonian_isEssentiallySelfAdjoint N m hm nuclei).isClosable
    (exchange N σ) (exchange_mem_domain N m hm nuclei σ)
    (spinHamiltonian_exchange N m hm nuclei σ) Ψ

/-- The self-adjoint molecular Hamiltonian of `N` electrons: the part of the closed
`spinHamiltonian` in the antisymmetric subspace. -/
noncomputable def antisymmetricHamiltonianClosed :
    antisymmetricSubspace N →ₗ.[ℂ] antisymmetricSubspace N :=
  restrictTo (spinHamiltonian N m hm nuclei).closure (antisymmetricSubspace N)
    (signSubspace_invariant (exchange N) Equiv.Perm.sign
      (fun σ Ψ hΨ => (spinHamiltonian_closure_exchange N m hm nuclei σ ⟨Ψ, hΨ⟩).1)
      (fun σ Ψ => (spinHamiltonian_closure_exchange N m hm nuclei σ Ψ).2))

/-- **Closure on the antisymmetric subspace.** The closure of `antisymmetricHamiltonian` is the
part of the closed `spinHamiltonian` in the antisymmetric subspace. -/
theorem antisymmetricHamiltonian_closure :
    (antisymmetricHamiltonian N m hm nuclei).closure
      = antisymmetricHamiltonianClosed N m hm nuclei :=
  closure_restrictTo_signSubspace (spinHamiltonian_isEssentiallySelfAdjoint N m hm nuclei)
    (exchange N) Equiv.Perm.sign (exchange_mem_domain N m hm nuclei)
    (spinHamiltonian_exchange N m hm nuclei) _ _

/-- **Domain on the antisymmetric subspace.** An antisymmetric vector is in the domain of the
self-adjoint `N`-electron Hamiltonian exactly when each spin component is in the domain of the
closed kinetic operator. -/
theorem mem_antisymmetricHamiltonian_closure_domain_iff (Ψ : antisymmetricSubspace N) :
    Ψ ∈ (antisymmetricHamiltonian N m hm nuclei).closure.domain
      ↔ ∀ s, (Ψ : ElectronSpace N) s
          ∈ (molecularSystem N m hm nuclei).kineticOperator.closure.domain := by
  rw [antisymmetricHamiltonian_closure]
  exact mem_spinHamiltonian_closure_domain_iff N m hm nuclei (Ψ : ElectronSpace N)

/-- The closure is self-adjoint. -/
theorem antisymmetricHamiltonianClosed_isSelfAdjoint :
    IsSelfAdjoint (antisymmetricHamiltonianClosed N m hm nuclei) := by
  rw [← antisymmetricHamiltonian_closure]
  exact antisymmetricHamiltonian_isEssentiallySelfAdjoint N m hm nuclei

end Main

/-! ### The antisymmetric subspace is nonzero -/

section Nonzero
variable (N : ℕ)

/-- A configuration in which electron `i` sits at `(i, 0, 0)`. -/
noncomputable def ladderPoint : Space (3 * N) :=
  ⟨fun k => if (k : ℕ) % 3 = 0 then (((k : ℕ) / 3 : ℕ) : ℝ) else 0⟩

lemma ladderPoint_val (i : Fin N) (h : 3 * (i : ℕ) + 0 < 3 * N) :
    (ladderPoint N).val ⟨3 * (i : ℕ) + 0, h⟩ = (i : ℝ) := by
  simp [ladderPoint]

/-- A relabelling other than the identity moves the ball of radius `1/2` about `ladderPoint`
off itself. -/
lemma electronPerm_not_mem_ball {σ : Equiv.Perm (Fin N)} (hσ : σ ≠ 1) (x : Space (3 * N))
    (hx : x ∈ Metric.ball (ladderPoint N) (1 / 2)) :
    electronPerm σ x ∉ Metric.ball (ladderPoint N) (1 / 2) := by
  intro hRx
  obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
    by_contra hcon
    push Not at hcon
    exact hσ (Equiv.ext hcon)
  have hk : 3 * (σ i : ℕ) + 0 < 3 * N := by have := (σ i).2; omega
  have hk' : 3 * (i : ℕ) + 0 < 3 * N := by have := i.2; omega
  have h1 : |x.val ⟨3 * (σ i : ℕ) + 0, hk⟩ - (σ i : ℝ)| < 1 / 2 := by
    have := (Space.abs_eval_le_norm (x - ladderPoint N) ⟨3 * (σ i : ℕ) + 0, hk⟩).trans_lt
      (by rwa [Metric.mem_ball, dist_eq_norm] at hx)
    rw [← ladderPoint_val N (σ i) hk]
    simpa using this
  have h2 : |x.val ⟨3 * (σ i : ℕ) + 0, hk⟩ - (i : ℝ)| < 1 / 2 := by
    have := (Space.abs_eval_le_norm (electronPerm σ x - ladderPoint N) ⟨3 * (i : ℕ) + 0, hk'⟩).trans_lt
      (by rwa [Metric.mem_ball, dist_eq_norm] at hRx)
    have hb := blockPerm_apply_block σ i (0 : Fin 3)
    rw [← ladderPoint_val N i hk']
    have hv : (electronPerm σ x).val ⟨3 * (i : ℕ) + 0, hk'⟩ = x.val ⟨3 * (σ i : ℕ) + 0, hk⟩ := by
      simp only [electronPerm, coordPerm_val]
      exact congrArg x.val hb
    rw [← hv]
    simpa using this
  have h3 : |((σ i : ℕ) : ℝ) - ((i : ℕ) : ℝ)| < 1 := by
    have := abs_sub_lt_iff.mp h1
    have := abs_sub_lt_iff.mp h2
    rw [abs_sub_lt_iff]
    constructor <;> linarith
  have h4 : ((σ i : ℕ) : ℤ) = ((i : ℕ) : ℤ) := by
    have : |(((σ i : ℕ) : ℤ) - ((i : ℕ) : ℤ) : ℤ)| < 1 := by exact_mod_cast h3
    have := Int.abs_lt_one_iff.mp this
    omega
  exact hi (Fin.ext (by exact_mod_cast h4))

/-- **The antisymmetric subspace is nonzero** for every number of electrons. The witness is the
antisymmetrisation of the indicator of a small ball about `ladderPoint`, with equal spin
components. -/
theorem antisymmetricSubspace_ne_bot : antisymmetricSubspace N ≠ ⊥ := by
  have hmeas : MeasurableSet (Metric.ball (ladderPoint N) (1 / 2)) := Metric.isOpen_ball.measurableSet
  have hfin : volume (Metric.ball (ladderPoint N) (1 / 2)) ≠ ⊤ := measure_ball_lt_top.ne
  have hpos : 0 < volume (Metric.ball (ladderPoint N) (1 / 2)) :=
    Metric.measure_ball_pos volume _ (by norm_num)
  set ψ : SpaceDHilbertSpace (3 * N) := indicatorConstLp 2 hmeas hfin (1 : ℂ) with hψ
  have hψae : (ψ : Space (3 * N) → ℂ) =ᵐ[volume]
      (Metric.ball (ladderPoint N) (1 / 2)).indicator fun _ => (1 : ℂ) := indicatorConstLp_coeFn
  have hψ0 : ψ ≠ 0 := by
    intro h
    have hn : ‖ψ‖ = ‖(1 : ℂ)‖ * volume.real (Metric.ball (ladderPoint N) (1 / 2)) ^ (1 / (2 : ENNReal).toReal) :=
      norm_indicatorConstLp (by norm_num) (by norm_num)
    rw [h, norm_zero, norm_one, one_mul] at hn
    have hr : 0 < volume.real (Metric.ball (ladderPoint N) (1 / 2)) :=
      ENNReal.toReal_pos hpos.ne' hfin
    exact (Real.rpow_pos_of_pos hr _).ne hn
  have horthψ : ∀ σ : Equiv.Perm (Fin N), σ ≠ 1 → inner ℂ (lpComp (electronPerm σ) ψ) ψ = 0 := by
    intro σ hσ
    rw [MeasureTheory.L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    have h1 := (lpComp_ae (electronPerm σ) ψ).trans
      ((electronPerm σ).measurePreserving.quasiMeasurePreserving.ae_eq_comp hψae)
    filter_upwards [h1, hψae] with x hx1 hx2
    rw [hx1, hx2]
    by_cases hx : x ∈ Metric.ball (ladderPoint N) (1 / 2)
    · rw [Function.comp_apply, Set.indicator_of_notMem (electronPerm_not_mem_ball N hσ x hx),
        inner_zero_left]
      rfl
    · rw [Set.indicator_of_notMem hx, inner_zero_right]
      rfl
  set Ψ : ElectronSpace N := WithLp.toLp 2 (fun _ => ψ) with hΨ
  refine signSubspace_ne_bot (exchange N) Equiv.Perm.sign (Ψ := Ψ) ?_ ?_
  · intro h
    exact hψ0 (congrArg (fun Φ : ElectronSpace N => Φ (fun _ => 0)) h)
  · intro σ hσ
    rw [PiLp.inner_apply]
    exact Finset.sum_eq_zero fun s _ => horthψ σ hσ

end Nonzero

end SKEFTHawking.DFT
