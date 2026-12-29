import SKEFTHawking.MolecularElectronSpace

/-!
# The N-electron Hamiltonian is bounded below; its ground-state energy

The self-adjoint molecular Hamiltonian on the antisymmetric subspace of the spin-position
space is bounded below, its spectrum lies in a half-line, and the infimum of the energy over
normalised states is a finite real number.

## Inputs

* `molecularHamiltonian_lowerBound_of_relBound` (`MolecularHamiltonianCore`): the form lower
  bound `-b / (1 - a)` for the closed spinless Hamiltonian, an application of lean_dft's
  `LinearPMap.lowerBound_add_of_relBound` (`KatoRellichLowerBound`).
* `coulomb_isRelBounded`: constants `a < 1`, `b` exist. They are not computed.
* PhysLib's `spectrum`, `resolventSet`, `regularityDomain`,
  `IsSymmetric.Iio_subset_regularityDomain`, `IsSelfAdjoint.resolventSet_eq_regularityDomain`,
  `IsSelfAdjoint.spectrum_real`.
* `antisymmetricSubspace_ne_bot`, `antisymmetricHamiltonianClosed_isSelfAdjoint`,
  `molecularHamiltonian_isEssentiallySelfAdjoint_compactSupport`.

## Conventions

* `spectrum` is PhysLib's: the complement of the set of `z` for which `S - z` is a bijection
  from the domain onto the space with continuous inverse.
* `groundStateEnergy` is the infimum of `Re ⟪Ψ, H Ψ⟫` over antisymmetric `Ψ` of norm one in
  the domain of the self-adjoint Hamiltonian. It is shown to be the least point of the
  spectrum. It is not shown to be an eigenvalue.

## Derived

* `spectrum_subset_Ici_of_lowerBound`: a self-adjoint operator with form lower bound `c` has
  spectrum in `[c, ∞)`.
* `spinHamiltonian_closure_lowerBound`, `antisymmetricHamiltonianClosed_lowerBound`,
  `antisymmetricHamiltonianClosed_lowerBound_of_relBound`.
* `molecularHamiltonian_spectrum_subset`, `antisymmetricHamiltonianClosed_spectrum_subset`.
* `spinHamiltonianCompact_isEssentiallySelfAdjoint`, `spinHamiltonianCompact_closure`,
  `antisymmetricHamiltonianCompact_isEssentiallySelfAdjoint`,
  `antisymmetricHamiltonianCompact_closure`: compactly supported smooth functions form a core
  with spin and on the antisymmetric subspace.
* `groundStateEnergy`, `energyExpectations_nonempty`, `energyExpectations_bddBelow`,
  `groundStateEnergy_le`, `exists_energy_lt_groundStateEnergy_add`,
  `le_groundStateEnergy_of_relBound`,
  `antisymmetricHamiltonianClosed_spectrum_subset_Ici_groundStateEnergy`.
* `sInf_realNumericalRange_mem_spectrum` (general), `groundStateEnergy_mem_spectrum`,
  `isLeast_groundStateEnergy`: the infimum is the bottom of the spectrum.
-/

namespace SKEFTHawking.DFT

open LinearPMap Complex Set QuantumMechanics

/-! ### Semibounded operators: general lemmas -/

section General
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A form lower bound on `T` passes to `T` acting on each component. -/
lemma copies_lowerBound {ι : Type*} [Fintype ι] {T : H →ₗ.[ℂ] H} {c : ℝ}
    (h : ∀ x : T.domain, c * ‖(x : H)‖ ^ 2 ≤ (inner ℂ (T x) (x : H)).re)
    (Ψ : (copies ι T).domain) :
    c * ‖(Ψ : PiLp 2 (fun _ : ι => H))‖ ^ 2
      ≤ (inner ℂ (copies ι T Ψ) (Ψ : PiLp 2 (fun _ : ι => H))).re := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.inner_apply, Finset.mul_sum, Complex.re_sum]
  exact Finset.sum_le_sum fun s _ => h ⟨(Ψ : PiLp 2 (fun _ : ι => H)) s, Ψ.2 s⟩

/-- A form lower bound on `T` passes to the part of `T` in an invariant subspace. -/
lemma restrictTo_lowerBound {T : H →ₗ.[ℂ] H} {M : Submodule ℂ H}
    {hinv : ∀ x : T.domain, (x : H) ∈ M → T x ∈ M} {c : ℝ}
    (h : ∀ x : T.domain, c * ‖(x : H)‖ ^ 2 ≤ (inner ℂ (T x) (x : H)).re)
    (x : (restrictTo T M hinv).domain) :
    c * ‖(x : M)‖ ^ 2 ≤ (inner ℂ (restrictTo T M hinv x) (x : M)).re :=
  h ⟨((x : M) : H), x.2⟩

/-- A form lower bound is a lower bound of the real numerical range. -/
lemma mem_lowerBounds_realNumericalRange {S : H →ₗ.[ℂ] H} {c : ℝ}
    (h : ∀ x : S.domain, c * ‖(x : H)‖ ^ 2 ≤ (inner ℂ (S x) (x : H)).re) :
    c ∈ lowerBounds (IsSymmetric.realNumericalRange S) := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have hx1 : ‖(x : H)‖ = 1 := hx
  have := h x
  rw [hx1] at this
  show c ≤ (inner ℂ (x : H) (S x)).re
  rw [show (inner ℂ (x : H) (S x)).re = (inner ℂ (S x) (x : H)).re from by
    rw [← inner_conj_symm, Complex.conj_re]]
  simpa using this

variable [CompleteSpace H]

/-- **Spectrum of a semibounded self-adjoint operator.** If `c ‖x‖² ≤ Re ⟪S x, x⟫` on the domain
of the self-adjoint operator `S`, the spectrum of `S` lies in `[c, ∞)`. -/
theorem spectrum_subset_Ici_of_lowerBound {S : H →ₗ.[ℂ] H} (hS : IsSelfAdjoint S) {c : ℝ}
    (h : ∀ x : S.domain, c * ‖(x : H)‖ ^ 2 ≤ (inner ℂ (S x) (x : H)).re) :
    spectrum S ⊆ ofReal '' Ici c := by
  intro z hz
  obtain ⟨r, rfl⟩ := hS.spectrum_real hz
  refine ⟨r, ?_, rfl⟩
  by_contra hr
  have hreg : (ofReal r : ℂ) ∈ S.regularityDomain :=
    (LinearPMap.IsSelfAdjoint.isSymmetric hS).Iio_subset_regularityDomain
      (mem_lowerBounds_realNumericalRange h) ⟨r, show r < c from not_le.mp hr, rfl⟩
  rw [← hS.resolventSet'_eq_regularityDomain] at hreg
  exact hz hreg

/-- The numerical range of a self-adjoint operator on a nonzero space is nonempty. -/
lemma realNumericalRange_nonempty [Nontrivial H] {S : H →ₗ.[ℂ] H} (hS : IsSelfAdjoint S) :
    (IsSymmetric.realNumericalRange S).Nonempty := by
  refine (numericalRange_nonempty ?_).image _
  intro hbot
  have hd : Dense (S.domain : Set H) := hS.dense_domain
  rw [hbot] at hd
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have : x ∈ closure ((⊥ : Submodule ℂ H) : Set H) := hd x
  rw [Submodule.bot_coe, closure_singleton] at this
  exact hx this

omit [CompleteSpace H] in
/-- A lower bound of the real numerical range is a form lower bound. -/
lemma lowerBound_of_mem_lowerBounds {S : H →ₗ.[ℂ] H} {c : ℝ}
    (h : c ∈ lowerBounds (IsSymmetric.realNumericalRange S)) (x : S.domain) :
    c * ‖(x : H)‖ ^ 2 ≤ (inner ℂ (S x) (x : H)).re := by
  by_cases hx : x = 0
  · subst hx; simp
  have hn : 0 < ‖(x : H)‖ ^ 2 := by
    have : (x : H) ≠ 0 := fun h0 => hx (Subtype.ext h0)
    positivity
  have hmem := h ⟨_, mem_numericalRange hx, rfl⟩
  have hmem' : c ≤ (‖(x : H)‖ ^ 2)⁻¹ * (inner ℂ (x : H) (S x)).re := by
    rw [Complex.re_ofReal_mul] at hmem; exact hmem
  rw [show (inner ℂ (x : H) (S x)).re = (inner ℂ (S x) (x : H)).re from by
    rw [← inner_conj_symm, Complex.conj_re], ← div_eq_inv_mul, le_div_iff₀ hn] at hmem'
  exact hmem'

/-- If a real `e` is a form lower bound of the self-adjoint `S` and lies in the resolvent set,
then `e + c` is a form lower bound on unit vectors for some `c > 0`. -/
lemma exists_gap_of_mem_resolventSet {S : H →ₗ.[ℂ] H} (hS : IsSelfAdjoint S) {e : ℝ}
    (h : ∀ x : S.domain, e * ‖(x : H)‖ ^ 2 ≤ (inner ℂ (S x) (x : H)).re)
    (he : (ofReal e : ℂ) ∈ LinearPMap.resolventSet' S) :
    ∃ c > 0, ∀ x : S.domain, ‖(x : H)‖ = 1 → e + c ≤ (inner ℂ (S x) (x : H)).re := by
  obtain ⟨c, hc, hlow⟩ := S.resolventSet'_subset_regularityDomain he
  have hrange : (S - (ofReal e : ℂ) • 1).toFun.range = ⊤ := he.2.1
  refine ⟨c, hc, fun x hx => ?_⟩
  obtain ⟨y', hy'⟩ := LinearMap.range_eq_top.mp hrange (x : H)
  set y : S.domain := ⟨y', y'.2.1⟩ with hy
  have hyx : S y - (ofReal e : ℂ) • (y : H) = (x : H) := by
    simpa [LinearPMap.sub_apply, LinearPMap.smul_apply] using hy'
  have hynorm : ‖(y : H)‖ ≤ 1 / c := by
    have h1 : c * ‖(y : H)‖ ≤ ‖S y - (ofReal e : ℂ) • (y : H)‖ := hlow y
    rw [hyx, hx] at h1
    rw [le_div_iff₀ hc, mul_comm]; exact h1
  set z : S.domain := x - (ofReal c : ℂ) • y with hz
  have hpos := h z
  have hsym := LinearPMap.IsSelfAdjoint.isSymmetric hS
  have hSz : S z = S x - (ofReal c : ℂ) • S y := by
    rw [hz, S.map_sub, S.map_smul]
  have hzc : (z : H) = (x : H) - (ofReal c : ℂ) • (y : H) := rfl
  have hSy : S y = (x : H) + (ofReal e : ℂ) • (y : H) := by rw [← hyx]; abel
  have hxy : inner ℂ (S x) (y : H) = inner ℂ (x : H) (S y) := hsym x y
  have hxx : inner ℂ (x : H) (x : H) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hx]; simp
  have e1 : inner ℂ (S x - (ofReal e : ℂ) • (x : H)) (y : H) = 1 := by
    rw [inner_sub_left, inner_smul_left, hxy, hSy, inner_add_right, inner_smul_right, hxx]
    simp
  have hA : S z - (ofReal e : ℂ) • (z : H)
      = (S x - (ofReal e : ℂ) • (x : H)) - (ofReal c : ℂ) • (x : H) := by
    rw [hSz, hzc, hSy]; module
  have h0 : 0 ≤ (inner ℂ (S z - (ofReal e : ℂ) • (z : H)) (z : H)).re := by
    rw [inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K]
    have : ((starRingEnd ℂ) (ofReal e) * ((ofReal ‖(z : H)‖ : ℂ)) ^ 2).re = e * ‖(z : H)‖ ^ 2 := by
      rw [Complex.conj_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    simp only [Complex.sub_re]
    erw [this]; linarith
  have hcs : (inner ℂ (x : H) (y : H)).re ≤ 1 / c := by
    calc (inner ℂ (x : H) (y : H)).re ≤ ‖inner ℂ (x : H) (y : H)‖ := Complex.re_le_norm _
      _ ≤ ‖(x : H)‖ * ‖(y : H)‖ := norm_inner_le_norm _ _
      _ ≤ 1 / c := by rw [hx, one_mul]; exact hynorm
  have hu_x : inner ℂ (S x - (ofReal e : ℂ) • (x : H)) (x : H) = inner ℂ (S x) (x : H) - e := by
    rw [inner_sub_left, inner_smul_left, hxx]; simp
  have hval : inner ℂ ((S x - (ofReal e : ℂ) • (x : H)) - (ofReal c : ℂ) • (x : H))
      ((x : H) - (ofReal c : ℂ) • (y : H))
      = inner ℂ (S x) (x : H) - e - c - c + c * c * inner ℂ (x : H) (y : H) := by
    generalize hu : S x - (ofReal e : ℂ) • (x : H) = u at e1 hu_x
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, e1, hu_x, hxx,
      Complex.conj_ofReal]
    ring
  rw [hA, hzc, hval] at h0
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] at h0
  have him : ((ofReal c : ℂ) * (ofReal c : ℂ)).im = 0 := by simp
  rw [him, zero_mul, sub_zero] at h0
  have : c * (c * (inner ℂ (x : H) (y : H)).re) ≤ c := by
    have := mul_le_mul_of_nonneg_left hcs hc.le
    have h2 : c * (1 / c) = 1 := by field_simp
    nlinarith
  nlinarith
/-- **The infimum of the energy is in the spectrum.** For a self-adjoint operator bounded
below on a nonzero space, the infimum of `Re ⟪x, S x⟫` over the unit vectors of the domain
belongs to the spectrum. -/
theorem sInf_realNumericalRange_mem_spectrum [Nontrivial H] {S : H →ₗ.[ℂ] H}
    (hS : IsSelfAdjoint S) (hb : BddBelow (IsSymmetric.realNumericalRange S)) :
    (ofReal (sInf (IsSymmetric.realNumericalRange S)) : ℂ) ∈ spectrum S := by
  by_contra hn
  have he : (ofReal (sInf (IsSymmetric.realNumericalRange S)) : ℂ) ∈ LinearPMap.resolventSet' S :=
    not_not.mp hn
  have hform := lowerBound_of_mem_lowerBounds (S := S)
    (c := sInf (IsSymmetric.realNumericalRange S)) (fun _ hx => csInf_le hb hx)
  obtain ⟨c, hc, hgap⟩ := exists_gap_of_mem_resolventSet hS hform he
  have hle : sInf (IsSymmetric.realNumericalRange S) + c
      ≤ sInf (IsSymmetric.realNumericalRange S) := by
    refine le_csInf (realNumericalRange_nonempty hS) ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have := hgap x hx
    show _ ≤ (inner ℂ (x : H) (S x)).re
    rw [show (inner ℂ (x : H) (S x)).re = (inner ℂ (S x) (x : H)).re from by
      rw [← inner_conj_symm, Complex.conj_re]]
    exact this
  linarith

end General

/-! ### Lower bounds with spin and on the antisymmetric subspace -/

section Bounds
variable (N : ℕ) (m : ℝ) (hm : 0 < m) (nuclei : Finset (Space 3 × ℝ))

/-- **Lower bound with spin.** The closed Hamiltonian on the electron space has the lower bound
of the closed spinless Hamiltonian. -/
theorem spinHamiltonian_closure_lowerBound {c : ℝ}
    (h : ∀ ψ : (molecularSystem N m hm nuclei).hamiltonianOperator.closure.domain,
      c * ‖(ψ : SpaceDHilbertSpace (3 * N))‖ ^ 2
        ≤ (inner ℂ ((molecularSystem N m hm nuclei).hamiltonianOperator.closure ψ)
            (ψ : SpaceDHilbertSpace (3 * N))).re)
    (Ψ : (spinHamiltonian N m hm nuclei).closure.domain) :
    c * ‖(Ψ : ElectronSpace N)‖ ^ 2
      ≤ (inner ℂ ((spinHamiltonian N m hm nuclei).closure Ψ) (Ψ : ElectronSpace N)).re := by
  have key : ∀ (S : ElectronSpace N →ₗ.[ℂ] ElectronSpace N),
      S = copies (Fin N → Fin 2) (molecularSystem N m hm nuclei).hamiltonianOperator.closure →
      ∀ Ψ : S.domain, c * ‖(Ψ : ElectronSpace N)‖ ^ 2
        ≤ (inner ℂ (S Ψ) (Ψ : ElectronSpace N)).re := by
    rintro S rfl Ψ
    exact copies_lowerBound h Ψ
  exact key _ (spinHamiltonian_closure N m hm nuclei) Ψ

/-- **Lower bound on the antisymmetric subspace.** -/
theorem antisymmetricHamiltonianClosed_lowerBound {c : ℝ}
    (h : ∀ ψ : (molecularSystem N m hm nuclei).hamiltonianOperator.closure.domain,
      c * ‖(ψ : SpaceDHilbertSpace (3 * N))‖ ^ 2
        ≤ (inner ℂ ((molecularSystem N m hm nuclei).hamiltonianOperator.closure ψ)
            (ψ : SpaceDHilbertSpace (3 * N))).re)
    (Ψ : (antisymmetricHamiltonianClosed N m hm nuclei).domain) :
    c * ‖(Ψ : antisymmetricSubspace N)‖ ^ 2
      ≤ (inner ℂ (antisymmetricHamiltonianClosed N m hm nuclei Ψ)
          (Ψ : antisymmetricSubspace N)).re :=
  restrictTo_lowerBound (spinHamiltonian_closure_lowerBound N m hm nuclei h) Ψ

/-- **Explicit bound.** If the Coulomb potential is bounded relative to the closed kinetic
operator with constants `a < 1` and `b`, the self-adjoint `N`-electron Hamiltonian on the
antisymmetric subspace is bounded below by `-b / (1 - a)`. -/
theorem antisymmetricHamiltonianClosed_lowerBound_of_relBound {a b : ℝ} (ha0 : 0 ≤ a) (ha : a < 1) (hb : 0 ≤ b)
    (hrel : IsRelBounded (molecularSystem N m hm nuclei).kineticOperator.closure
      (molecularSystem N m hm nuclei).potentialOperator a b)
    (Ψ : (antisymmetricHamiltonianClosed N m hm nuclei).domain) :
    -(b / (1 - a)) * ‖(Ψ : antisymmetricSubspace N)‖ ^ 2
      ≤ (inner ℂ (antisymmetricHamiltonianClosed N m hm nuclei Ψ)
          (Ψ : antisymmetricSubspace N)).re :=
  antisymmetricHamiltonianClosed_lowerBound N m hm nuclei
    (molecularHamiltonian_lowerBound_of_relBound N m hm nuclei ha0 ha hb hrel) Ψ

/-- **Spectrum, spinless.** The spectrum of the self-adjoint molecular Hamiltonian lies in
`[-b / (1 - a), ∞)`. -/
theorem molecularHamiltonian_spectrum_subset {a b : ℝ} (ha0 : 0 ≤ a) (ha : a < 1) (hb : 0 ≤ b)
    (hrel : IsRelBounded (molecularSystem N m hm nuclei).kineticOperator.closure
      (molecularSystem N m hm nuclei).potentialOperator a b) :
    spectrum (molecularSystem N m hm nuclei).hamiltonianOperator.closure
      ⊆ ofReal '' Ici (-(b / (1 - a))) :=
  spectrum_subset_Ici_of_lowerBound (molecularHamiltonian_isEssentiallySelfAdjoint N m hm nuclei)
    (molecularHamiltonian_lowerBound_of_relBound N m hm nuclei ha0 ha hb hrel)

/-- **Spectrum on the antisymmetric subspace.** The spectrum of the self-adjoint `N`-electron
Hamiltonian lies in `[-b / (1 - a), ∞)`. -/
theorem antisymmetricHamiltonianClosed_spectrum_subset {a b : ℝ} (ha0 : 0 ≤ a) (ha : a < 1) (hb : 0 ≤ b)
    (hrel : IsRelBounded (molecularSystem N m hm nuclei).kineticOperator.closure
      (molecularSystem N m hm nuclei).potentialOperator a b) :
    spectrum (antisymmetricHamiltonianClosed N m hm nuclei)
      ⊆ ofReal '' Ici (-(b / (1 - a))) :=
  spectrum_subset_Ici_of_lowerBound (antisymmetricHamiltonianClosed_isSelfAdjoint N m hm nuclei)
    (antisymmetricHamiltonianClosed_lowerBound_of_relBound N m hm nuclei ha0 ha hb hrel)

end Bounds

/-! ### Compactly supported smooth functions as a core, with spin and antisymmetry -/

section CompactCore
variable (N : ℕ) (m : ℝ) (hm : 0 < m) (nuclei : Finset (Space 3 × ℝ))

/-- Composition with a linear isometry preserves the compactly supported smooth classes. -/
lemma lpComp_mem_compactSchwartzSubmodule {d : ℕ} (R : Space d ≃ₗᵢ[ℝ] Space d)
    {ψ : SpaceDHilbertSpace d} (hψ : ψ ∈ compactSchwartzSubmodule d) :
    lpComp R ψ ∈ compactSchwartzSubmodule d := by
  obtain ⟨g, hg, rfl⟩ := hψ
  exact ⟨schwartzComp R g, hg.comp_isClosedEmbedding R.toHomeomorph.isClosedEmbedding,
    (lpComp_schwartzIncl R g).symm⟩

/-- The Hamiltonian on the electron space, restricted to the vectors all of whose spin
components are compactly supported smooth functions. -/
noncomputable def spinHamiltonianCompact : ElectronSpace N →ₗ.[ℂ] ElectronSpace N :=
  copies (Fin N → Fin 2) ((molecularSystem N m hm nuclei).hamiltonianOperator.domRestrict
    (compactSchwartzSubmodule (3 * N)))

/-- The domain of `spinHamiltonianCompact`: every spin component is the class of a compactly
supported smooth function. -/
lemma mem_spinHamiltonianCompact_domain_iff (Ψ : ElectronSpace N) :
    Ψ ∈ (spinHamiltonianCompact N m hm nuclei).domain
      ↔ ∀ s, Ψ s ∈ compactSchwartzSubmodule (3 * N) := by
  refine ⟨fun h s => (h s).1, fun h s => ⟨h s, ?_⟩⟩
  rw [molecularHamiltonian_domain]
  obtain ⟨g, -, hg⟩ := h s
  exact ⟨g, hg⟩

/-- **Core with spin.** The Hamiltonian on the electron space is essentially self-adjoint on
the vectors with compactly supported smooth spin components. -/
theorem spinHamiltonianCompact_isEssentiallySelfAdjoint :
    (spinHamiltonianCompact N m hm nuclei).IsEssentiallySelfAdjoint :=
  isEssentiallySelfAdjoint_copies
    (molecularHamiltonian_isEssentiallySelfAdjoint_compactSupport N m hm nuclei)

lemma spinHamiltonianCompact_le :
    spinHamiltonianCompact N m hm nuclei ≤ spinHamiltonian N m hm nuclei :=
  copies_mono LinearPMap.domRestrict_le

/-- Its closure is the closure of the Hamiltonian on the Schwartz core. -/
theorem spinHamiltonianCompact_closure :
    (spinHamiltonianCompact N m hm nuclei).closure = (spinHamiltonian N m hm nuclei).closure :=
  ((spinHamiltonianCompact_isEssentiallySelfAdjoint N m hm nuclei).unique_self_adjoint_extension
    ((spinHamiltonianCompact_le N m hm nuclei).trans (LinearPMap.le_closure _))
    (spinHamiltonian_isEssentiallySelfAdjoint N m hm nuclei)).symm

lemma exchange_mem_compact_domain (τ : Equiv.Perm (Fin N)) (Ψ : ElectronSpace N)
    (hΨ : Ψ ∈ (spinHamiltonianCompact N m hm nuclei).domain) :
    exchange N τ Ψ ∈ (spinHamiltonianCompact N m hm nuclei).domain := fun s =>
  ⟨lpComp_mem_compactSchwartzSubmodule (electronPerm τ) (hΨ (s ∘ τ)).1,
    (hamiltonianOperator_lpComp (molecularSystem N m hm nuclei) (electronPerm τ)
      (molecularCoulombPotential_electronPerm nuclei τ) ⟨Ψ (s ∘ τ), (hΨ (s ∘ τ)).2⟩).1⟩

lemma spinHamiltonianCompact_exchange (τ : Equiv.Perm (Fin N))
    (Ψ : (spinHamiltonianCompact N m hm nuclei).domain) :
    spinHamiltonianCompact N m hm nuclei
        ⟨exchange N τ Ψ, exchange_mem_compact_domain N m hm nuclei τ Ψ Ψ.2⟩
      = exchange N τ (spinHamiltonianCompact N m hm nuclei Ψ) :=
  PiLp.ext fun s =>
    (hamiltonianOperator_lpComp (molecularSystem N m hm nuclei) (electronPerm τ)
      (molecularCoulombPotential_electronPerm nuclei τ) ⟨_, (Ψ.2 (s ∘ τ)).2⟩).2

/-- The `N`-electron Hamiltonian on the antisymmetric vectors with compactly supported smooth
spin components. -/
noncomputable def antisymmetricHamiltonianCompact :
    antisymmetricSubspace N →ₗ.[ℂ] antisymmetricSubspace N :=
  restrictTo (spinHamiltonianCompact N m hm nuclei) (antisymmetricSubspace N)
    (signSubspace_invariant (exchange N) Equiv.Perm.sign
      (exchange_mem_compact_domain N m hm nuclei) (spinHamiltonianCompact_exchange N m hm nuclei))

/-- **Core on the antisymmetric subspace.** The `N`-electron Hamiltonian is essentially
self-adjoint on the antisymmetric vectors with compactly supported smooth spin components. -/
theorem antisymmetricHamiltonianCompact_isEssentiallySelfAdjoint :
    (antisymmetricHamiltonianCompact N m hm nuclei).IsEssentiallySelfAdjoint :=
  isEssentiallySelfAdjoint_restrictTo_signSubspace
    (spinHamiltonianCompact_isEssentiallySelfAdjoint N m hm nuclei) (exchange N)
    Equiv.Perm.sign (exchange_mem_compact_domain N m hm nuclei)
    (spinHamiltonianCompact_exchange N m hm nuclei) _

/-- Its closure is the self-adjoint `N`-electron Hamiltonian. -/
theorem antisymmetricHamiltonianCompact_closure :
    (antisymmetricHamiltonianCompact N m hm nuclei).closure
      = antisymmetricHamiltonianClosed N m hm nuclei :=
  ((antisymmetricHamiltonianCompact_isEssentiallySelfAdjoint N m hm
    nuclei).unique_self_adjoint_extension
    (restrictTo_mono ((spinHamiltonianCompact_le N m hm nuclei).trans (LinearPMap.le_closure _))
      _ _ _)
    (antisymmetricHamiltonianClosed_isSelfAdjoint N m hm nuclei)).symm

end CompactCore

/-! ### The ground-state energy -/

section GroundState
variable (N : ℕ) (m : ℝ) (hm : 0 < m) (nuclei : Finset (Space 3 × ℝ))

instance : Nontrivial (antisymmetricSubspace N) :=
  (Submodule.nontrivial_iff_ne_bot).mpr (antisymmetricSubspace_ne_bot N)

/-- The ground-state energy of `N` electrons in the field of the nuclei: the infimum of
`Re ⟪Ψ, H Ψ⟫` over antisymmetric `Ψ` of norm one in the domain of the self-adjoint
Hamiltonian. It is the bottom of the spectrum (`isLeast_groundStateEnergy`); it is not shown
to be an eigenvalue. -/
noncomputable def groundStateEnergy : ℝ :=
  sInf (IsSymmetric.realNumericalRange (antisymmetricHamiltonianClosed N m hm nuclei))

/-- The set of energy expectation values is nonempty. -/
theorem energyExpectations_nonempty :
    (IsSymmetric.realNumericalRange (antisymmetricHamiltonianClosed N m hm nuclei)).Nonempty :=
  realNumericalRange_nonempty (antisymmetricHamiltonianClosed_isSelfAdjoint N m hm nuclei)

/-- The set of energy expectation values is bounded below. -/
theorem energyExpectations_bddBelow :
    BddBelow (IsSymmetric.realNumericalRange (antisymmetricHamiltonianClosed N m hm nuclei)) := by
  obtain ⟨a, b, ha0, ha, hb, hrel⟩ := coulomb_isRelBounded m hm nuclei
  exact ⟨_, mem_lowerBounds_realNumericalRange
    (antisymmetricHamiltonianClosed_lowerBound_of_relBound N m hm nuclei ha0 ha hb hrel)⟩

/-- **Variational principle.** Every normalised antisymmetric state in the domain has energy at
least the ground-state energy. -/
theorem groundStateEnergy_le (Ψ : (antisymmetricHamiltonianClosed N m hm nuclei).domain)
    (hΨ : ‖(Ψ : antisymmetricSubspace N)‖ = 1) :
    groundStateEnergy N m hm nuclei
      ≤ (inner ℂ (Ψ : antisymmetricSubspace N)
          (antisymmetricHamiltonianClosed N m hm nuclei Ψ)).re :=
  csInf_le (energyExpectations_bddBelow N m hm nuclei) ⟨_, ⟨Ψ, hΨ, rfl⟩, rfl⟩

/-- **The ground-state energy is approached**: states of norm one come within any
`ε > 0` of it. With `groundStateEnergy_le` this says it is a finite infimum, not a convention
for an empty or unbounded set. -/
theorem exists_energy_lt_groundStateEnergy_add {ε : ℝ} (hε : 0 < ε) :
    ∃ Ψ : (antisymmetricHamiltonianClosed N m hm nuclei).domain,
      ‖(Ψ : antisymmetricSubspace N)‖ = 1 ∧
      (inner ℂ (Ψ : antisymmetricSubspace N)
          (antisymmetricHamiltonianClosed N m hm nuclei Ψ)).re
        < groundStateEnergy N m hm nuclei + ε := by
  obtain ⟨_, ⟨_, ⟨Ψ, hΨ, rfl⟩, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt (energyExpectations_nonempty N m hm nuclei)
      (lt_add_of_pos_right (groundStateEnergy N m hm nuclei) hε)
  exact ⟨Ψ, hΨ, hlt⟩

/-- The ground-state energy is at least `-b / (1 - a)`. -/
theorem le_groundStateEnergy_of_relBound {a b : ℝ} (ha0 : 0 ≤ a) (ha : a < 1) (hb : 0 ≤ b)
    (hrel : IsRelBounded (molecularSystem N m hm nuclei).kineticOperator.closure
      (molecularSystem N m hm nuclei).potentialOperator a b) :
    -(b / (1 - a)) ≤ groundStateEnergy N m hm nuclei :=
  le_csInf (energyExpectations_nonempty N m hm nuclei)
    (mem_lowerBounds_realNumericalRange
      (antisymmetricHamiltonianClosed_lowerBound_of_relBound N m hm nuclei ha0 ha hb hrel))

/-- **The spectrum starts no lower than the ground-state energy.** -/
theorem antisymmetricHamiltonianClosed_spectrum_subset_Ici_groundStateEnergy :
    spectrum (antisymmetricHamiltonianClosed N m hm nuclei)
      ⊆ ofReal '' Ici (groundStateEnergy N m hm nuclei) := by
  have hS := antisymmetricHamiltonianClosed_isSelfAdjoint N m hm nuclei
  intro z hz
  obtain ⟨r, rfl⟩ := hS.spectrum_real hz
  refine ⟨r, ?_, rfl⟩
  by_contra hr
  have hreg : (ofReal r : ℂ) ∈ (antisymmetricHamiltonianClosed N m hm nuclei).regularityDomain :=
    (LinearPMap.IsSelfAdjoint.isSymmetric hS).Iio_subset_regularityDomain
      (fun _ hx => csInf_le (energyExpectations_bddBelow N m hm nuclei) hx)
      ⟨r, show r < groundStateEnergy N m hm nuclei from not_le.mp hr, rfl⟩
  rw [← hS.resolventSet'_eq_regularityDomain] at hreg
  exact hz hreg

/-- **The ground-state energy is in the spectrum.** -/
theorem groundStateEnergy_mem_spectrum :
    (ofReal (groundStateEnergy N m hm nuclei) : ℂ)
      ∈ spectrum (antisymmetricHamiltonianClosed N m hm nuclei) :=
  sInf_realNumericalRange_mem_spectrum (antisymmetricHamiltonianClosed_isSelfAdjoint N m hm nuclei)
    (energyExpectations_bddBelow N m hm nuclei)

/-- **The ground-state energy is the bottom of the spectrum**: it is the least real number in
the spectrum of the self-adjoint `N`-electron Hamiltonian. The spectrum is real
(`antisymmetricHamiltonianClosed_spectrum_subset_Ici_groundStateEnergy`), so this set of reals is
all of it. -/
theorem isLeast_groundStateEnergy :
    IsLeast {r : ℝ | (ofReal r : ℂ) ∈ spectrum (antisymmetricHamiltonianClosed N m hm nuclei)}
      (groundStateEnergy N m hm nuclei) := by
  refine ⟨groundStateEnergy_mem_spectrum N m hm nuclei, fun r hr => ?_⟩
  obtain ⟨r', hr', hrr⟩ :=
    antisymmetricHamiltonianClosed_spectrum_subset_Ici_groundStateEnergy N m hm nuclei hr
  rw [Complex.ofReal_injective hrr] at hr'
  exact hr'

end GroundState

end SKEFTHawking.DFT
