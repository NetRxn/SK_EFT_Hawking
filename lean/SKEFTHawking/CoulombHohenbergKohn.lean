import SKEFTHawking.CoulombPotentialRigidity
import SKEFTHawking.HohenbergKohnUniqueness
import SKEFTHawking.LevyLiebElectrons
import SKEFTHawking.MolecularExplicitBound

/-!
# The ground-state density fixes the nuclei

`N ≥ 1` spin-half electrons of mass `m` move in the potential `v(r) = c - Σ_p Z_p / |r - R_p|` of
finitely many fixed nuclei with real charges, and repel each other by `1 / |r - r'|`. If ground
states in two such potentials have the same density almost everywhere, the nuclear charge measures
`Σ_p Z_p δ_{R_p}` agree (`hohenberg_kohn_coulomb`). The potentials then differ by the constant
`c - c'`, and the ground-state energies by `N (c - c')`. Ground states may be degenerate.

## Argument

* A ground state solves the Schrödinger equation
  (`ElectronState.IsCoulombGroundState.hamiltonian_apply`). Subtracting the equations of a common
  ground state `Ψ` of two potentials leaves `Σ_i (v - w)(x_i) Ψ = (E_v - E_w) Ψ`.
* `Ψ` is nonzero on a set of positive measure, and there `Σ_i (v - w)(x_i)` is constant.
  `sum_coulombPotential_rigidity` then gives equal charge measures. No unique continuation theorem
  for `Ψ` is used.
* So if the charge measures differ, the potentials have no common ground state and both variational
  inequalities are strict. For equal densities their sum is a contradiction (Hohenberg and Kohn
  1964).

This proves the strict inequalities that `hohenberg_kohn_uniqueness` takes as hypotheses
(`ElectronState.coulombGroundEnergy_lt_of_chargeMeasure_ne`), and the proof of
`hohenberg_kohn_coulomb` ends by applying that theorem.

## Existence of ground states

That a ground state exists is a hypothesis. It is proved here for one electron and one nucleus of
positive charge (`exists_isCoulombGroundState_one_electron`), where the energy is `-m Z² / (2 ℏ²)`
(`groundStateEnergy_one_electron`). The lower bound is `atom_groundStateEnergy_ge`; the state is
`e^{-κ |x - R|}` with `κ = m Z / ℏ²`, shown here to be in the domain of the self-adjoint operator.
For more electrons or nuclei existence is not proved here.

## Scope

* Fixed nuclei, non-relativistic electrons, no magnetic field and no spin-dependent term. The
  potentials are finite Coulomb sums plus a constant; other potentials are not treated. The two
  systems that are compared have the same number of electrons, mass and electron repulsion.
* States are in the domain of the self-adjoint Hamiltonian, whose spin components are `H²`
  (`mem_antisymmetricHamiltonian_closure_domain_iff_sobolev` in `MolecularSobolevDomain`). A
  ground state is a minimiser over these states. Minimisers of the energy form over `H¹` are not
  considered, and no comparison is proved.
* The repulsion between the nuclei is a constant of the energy and is not included.
* Nothing is said about approximate functionals, or about which functions are ground-state
  densities.

## References

* P. Hohenberg and W. Kohn, Phys. Rev. 136, B864 (1964).
* M. Levy, Proc. Natl. Acad. Sci. USA 76, 6062 (1979), for the constrained search in
  `LevyLiebElectrons`.
* `docs/audits/2026-10-17-publication-substance-construction/D10_COULOMB_HOHENBERG_KOHN.md` has the
  written argument followed here, on the form domain `H¹` and for any finite number of spin labels.
-/

namespace SKEFTHawking.DFT
open MeasureTheory QuantumMechanics Filter

/-! ### A vector attaining a form lower bound is an eigenvector -/

section General
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- If the symmetric, densely defined operator `S` satisfies `Re ⟪S x, x⟫ ≥ e ‖x‖²` and equality
holds at `x`, then `S x = e x`. -/
theorem apply_eq_smul_of_attains_lowerBound {S : H →ₗ.[ℂ] H} (hS : S.IsSymmetric)
    (hd : Dense (S.domain : Set H)) {e : ℝ}
    (h : ∀ x : S.domain, e * ‖(x : H)‖ ^ 2 ≤ (inner ℂ (S x) (x : H)).re) (x : S.domain)
    (hx : (inner ℂ (S x) (x : H)).re = e * ‖(x : H)‖ ^ 2) : S x = (e : ℂ) • (x : H) := by
  set w : H := S x - (e : ℂ) • (x : H) with hw
  have key : ∀ z : S.domain, (inner ℂ w (z : H)).re = 0 := by
    intro z
    set b := (inner ℂ w (z : H)).re with hb
    set a := (inner ℂ (S z) (z : H)).re - e * ‖(z : H)‖ ^ 2 with ha
    have ha0 : 0 ≤ a := sub_nonneg.2 (h z)
    have hquad : ∀ t : ℝ, 0 ≤ 2 * t * b + t ^ 2 * a := by
      intro t
      have h1 := h (x + (t : ℂ) • z)
      have h2 : ((x + (t : ℂ) • z : S.domain) : H) = (x : H) + (t : ℂ) • (z : H) := rfl
      have hsym : (inner ℂ (S z) (x : H)).re = (inner ℂ (S x) (z : H)).re := by
        have h3 : inner ℂ (S z) (x : H) = inner ℂ (z : H) (S x) := hS z x
        rw [h3, ← inner_conj_symm, Complex.conj_re]
      have hsym' : (inner ℂ (z : H) (x : H)).re = (inner ℂ (x : H) (z : H)).re := by
        rw [← inner_conj_symm, Complex.conj_re]
      have e1 : (inner ℂ (S (x + (t : ℂ) • z)) ((x + (t : ℂ) • z : S.domain) : H)).re
          = (inner ℂ (S x) (x : H)).re + 2 * t * (inner ℂ (S x) (z : H)).re
            + t ^ 2 * (inner ℂ (S z) (z : H)).re := by
        rw [h2, LinearPMap.map_add, LinearPMap.map_smul, inner_add_left, inner_add_right,
          inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
          Complex.conj_ofReal]
        simp only [Complex.add_re, Complex.re_ofReal_mul]
        rw [hsym]; ring
      have e2 : ‖((x + (t : ℂ) • z : S.domain) : H)‖ ^ 2
          = ‖(x : H)‖ ^ 2 + 2 * t * (inner ℂ (x : H) (z : H)).re + t ^ 2 * ‖(z : H)‖ ^ 2 := by
        rw [h2, @norm_add_sq ℂ, inner_smul_right, norm_smul, Complex.norm_real, mul_pow,
          Real.norm_eq_abs, sq_abs]
        show _ + 2 * ((t : ℂ) * _).re + _ = _
        rw [Complex.re_ofReal_mul]; ring
      have e3 : b = (inner ℂ (S x) (z : H)).re - e * (inner ℂ (x : H) (z : H)).re := by
        rw [hb, hw, inner_sub_left, inner_smul_left, Complex.conj_ofReal, Complex.sub_re,
          Complex.re_ofReal_mul]
      rw [e1, e2] at h1
      rw [e3, ha]
      linarith
    have hq := hquad (-b / (a + 1))
    have hpos : 0 < a + 1 := by linarith
    have e4 : 2 * (-b / (a + 1)) * b + (-b / (a + 1)) ^ 2 * a
        = -(b ^ 2 * (a + 2)) / (a + 1) ^ 2 := by
      field_simp; ring
    rw [e4, le_div_iff₀ (by positivity), zero_mul] at hq
    nlinarith [mul_nonneg (sq_nonneg b) ha0]
  have hall : ∀ y : H, (inner ℂ w y).re = 0 := by
    have hcl : IsClosed {y : H | (inner ℂ w y).re = 0} :=
      isClosed_eq (by fun_prop) continuous_const
    intro y
    exact hcl.closure_subset_iff.2 (fun z hz => key ⟨z, hz⟩) (hd y)
  have h0 : ‖w‖ ^ 2 = 0 := by
    rw [← hall w]; exact (inner_self_eq_norm_sq (𝕜 := ℂ) w).symm
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0))

end General

section Energy
variable {N : ℕ} {m : ℝ} {hm : 0 < m}

/-- The energy `⟪Ψ, (T + V_ee) Ψ⟫ + ∫ n v` of `Ψ` in the external potential
`v(r) = c - Σ_p Z_p / |r - R_p|`, with `n` the density of `Ψ`. -/
noncomputable def ElectronState.coulombEnergy (Ψ : ElectronState N m hm) (c : ℝ)
    (nuclei : Finset (Space 3 × ℝ)) : ℝ :=
  Ψ.internalEnergy + ∫ r, Ψ.density r * coulombPotential c nuclei r

/-- The density of any state pairs integrably with any of these potentials. The states of one
potential therefore have finite energy in every other. -/
theorem ElectronState.integrable_density_mul_coulombPotential (Ψ : ElectronState N m hm) (c : ℝ)
    (nuclei : Finset (Space 3 × ℝ)) :
    Integrable fun r => Ψ.density r * coulombPotential c nuclei r := by
  have h := ((integrable_electronDensity Ψ.wave).mul_const c).add
    (Ψ.integrable_density_mul_nuclearPotential nuclei)
  refine h.congr (.of_forall fun r => ?_)
  show Ψ.density r * c + Ψ.density r * nuclearPotential nuclei r
    = Ψ.density r * (c + nuclearPotential nuclei r)
  ring

/-- The energy is the expectation of the self-adjoint Hamiltonian of the nuclei, plus `N c`. -/
theorem ElectronState.coulombEnergy_eq (Ψ : ElectronState N m hm) (c : ℝ)
    (nuclei : Finset (Space 3 × ℝ)) : Ψ.coulombEnergy c nuclei = Ψ.energy nuclei + N * c := by
  have h : ∫ r, Ψ.density r * coulombPotential c nuclei r
      = ∫ r, (Ψ.density r * c + Ψ.density r * nuclearPotential nuclei r) :=
    integral_congr_ae (.of_forall fun r => mul_add _ _ _)
  have hi : Integrable Ψ.density := integrable_electronDensity Ψ.wave
  rw [ElectronState.coulombEnergy, h, integral_add (hi.mul_const c)
    (Ψ.integrable_density_mul_nuclearPotential nuclei), integral_mul_const, Ψ.energy_eq,
    Ψ.integral_density]
  ring

variable (N m hm) in
/-- The ground-state energy of `N` electrons in the potential `c - Σ_p Z_p / |r - R_p|`: the
infimum of the energy over all states. -/
noncomputable def coulombGroundEnergy (c : ℝ) (nuclei : Finset (Space 3 × ℝ)) : ℝ :=
  ⨅ Ψ : ElectronState N m hm, Ψ.coulombEnergy c nuclei

lemma ElectronState.groundStateEnergy_le_energy (Ψ : ElectronState N m hm)
    (nuclei : Finset (Space 3 × ℝ)) : groundStateEnergy N m hm nuclei ≤ Ψ.energy nuclei :=
  groundStateEnergy_le N m hm nuclei ⟨Ψ.1, Ψ.mem_domain nuclei⟩ Ψ.2

lemma le_groundStateEnergy_of_forall {nuclei : Finset (Space 3 × ℝ)} {e : ℝ}
    (h : ∀ Ψ : ElectronState N m hm, e ≤ Ψ.energy nuclei) :
    e ≤ groundStateEnergy N m hm nuclei := by
  refine le_csInf (energyExpectations_nonempty N m hm nuclei) ?_
  rintro _ ⟨_, ⟨Φ, hΦ, rfl⟩, rfl⟩
  have hmem : (Φ : antisymmetricSubspace N) ∈ (antisymmetricHamiltonianClosed N m hm ∅).domain :=
    (mem_spinHamiltonian_closure_domain_iff N m hm ∅ _).2
      ((mem_spinHamiltonian_closure_domain_iff N m hm nuclei _).1 Φ.2)
  exact h ⟨⟨Φ, hmem⟩, hΦ⟩

lemma bddBelow_coulombEnergy (c : ℝ) (nuclei : Finset (Space 3 × ℝ)) :
    BddBelow (Set.range fun Ψ : ElectronState N m hm => Ψ.coulombEnergy c nuclei) := by
  refine ⟨groundStateEnergy N m hm nuclei + N * c, ?_⟩
  rintro _ ⟨Ψ, rfl⟩
  show _ ≤ Ψ.coulombEnergy c nuclei
  rw [Ψ.coulombEnergy_eq]
  exact add_le_add_left (Ψ.groundStateEnergy_le_energy nuclei) _

/-- The ground-state energy with the constant `c` is the bottom of the spectrum of the
Hamiltonian of the nuclei, plus `N c`. -/
theorem coulombGroundEnergy_eq (c : ℝ) (nuclei : Finset (Space 3 × ℝ)) :
    coulombGroundEnergy N m hm c nuclei = groundStateEnergy N m hm nuclei + N * c := by
  refine le_antisymm ?_ (le_ciInf fun Ψ => ?_)
  · rw [← sub_le_iff_le_add]
    refine le_groundStateEnergy_of_forall fun Ψ => ?_
    rw [sub_le_iff_le_add, ← Ψ.coulombEnergy_eq]
    exact ciInf_le (bddBelow_coulombEnergy c nuclei) Ψ
  · rw [Ψ.coulombEnergy_eq]
    exact add_le_add_left (Ψ.groundStateEnergy_le_energy nuclei) _

/-- `Ψ` is a ground state in the potential `c - Σ_p Z_p / |r - R_p|`: it attains the infimum of the
energy. Several states may do so. -/
def ElectronState.IsCoulombGroundState (Ψ : ElectronState N m hm) (c : ℝ)
    (nuclei : Finset (Space 3 × ℝ)) : Prop :=
  Ψ.coulombEnergy c nuclei = coulombGroundEnergy N m hm c nuclei

lemma ElectronState.isCoulombGroundState_iff_forall_le {Ψ : ElectronState N m hm} {c : ℝ}
    {nuclei : Finset (Space 3 × ℝ)} : Ψ.IsCoulombGroundState c nuclei
      ↔ ∀ Φ : ElectronState N m hm, Ψ.coulombEnergy c nuclei ≤ Φ.coulombEnergy c nuclei :=
  ⟨fun h Φ => h.trans_le (ciInf_le (bddBelow_coulombEnergy c nuclei) Φ), fun h =>
    le_antisymm (le_ciInf h) (ciInf_le (bddBelow_coulombEnergy c nuclei) Ψ)⟩

lemma ElectronState.isCoulombGroundState_iff_energy {Ψ : ElectronState N m hm} {c : ℝ}
    {nuclei : Finset (Space 3 × ℝ)} : Ψ.IsCoulombGroundState c nuclei
      ↔ Ψ.energy nuclei = groundStateEnergy N m hm nuclei := by
  rw [ElectronState.IsCoulombGroundState, Ψ.coulombEnergy_eq, coulombGroundEnergy_eq]
  exact add_left_inj _

/-- The ground-state energy depends on the nuclei only through the charge measure. -/
lemma coulombGroundEnergy_congr {nuclei nuclei' : Finset (Space 3 × ℝ)} (c : ℝ)
    (h : chargeMeasure nuclei = chargeMeasure nuclei') :
    coulombGroundEnergy N m hm c nuclei = coulombGroundEnergy N m hm c nuclei' := by
  unfold coulombGroundEnergy ElectronState.coulombEnergy
  rw [coulombPotential_congr c h]

/-! ### Adding a constant -/

/-- **A constant shifts the energy by `N` times itself.** -/
theorem coulombGroundEnergy_add_const (c a : ℝ) (nuclei : Finset (Space 3 × ℝ)) :
    coulombGroundEnergy N m hm (c + a) nuclei = coulombGroundEnergy N m hm c nuclei + N * a := by
  rw [coulombGroundEnergy_eq, coulombGroundEnergy_eq]; ring

/-- **A constant does not change the ground states.** Hence it does not change the set of their
densities. -/
theorem ElectronState.isCoulombGroundState_add_const_iff {Ψ : ElectronState N m hm} {c : ℝ} (a : ℝ)
    {nuclei : Finset (Space 3 × ℝ)} :
    Ψ.IsCoulombGroundState (c + a) nuclei ↔ Ψ.IsCoulombGroundState c nuclei := by
  rw [isCoulombGroundState_iff_energy, isCoulombGroundState_iff_energy]

/-! ### The Schrödinger equation for a ground state -/

/-- **A ground state solves the Schrödinger equation** `H Ψ = E₀ Ψ`, where `H` is the self-adjoint
Hamiltonian of the nuclei. -/
theorem ElectronState.IsCoulombGroundState.hamiltonian_apply {Ψ : ElectronState N m hm} {c : ℝ}
    {nuclei : Finset (Space 3 × ℝ)} (h : Ψ.IsCoulombGroundState c nuclei) :
    antisymmetricHamiltonianClosed N m hm nuclei ⟨Ψ.1, Ψ.mem_domain nuclei⟩
      = (groundStateEnergy N m hm nuclei : ℂ) • (Ψ.1 : antisymmetricSubspace N) := by
  have hS := antisymmetricHamiltonianClosed_isSelfAdjoint N m hm nuclei
  refine apply_eq_smul_of_attains_lowerBound (LinearPMap.IsSelfAdjoint.isSymmetric hS)
    hS.dense_domain (lowerBound_of_mem_lowerBounds fun _ hx =>
      csInf_le (energyExpectations_bddBelow N m hm nuclei) hx) _ ?_
  have h1 : ‖(Ψ.1 : antisymmetricSubspace N)‖ = 1 := Ψ.2
  have h2 := ElectronState.isCoulombGroundState_iff_energy.1 h
  rw [← inner_conj_symm, Complex.conj_re]
  show Ψ.energy nuclei = _ * ‖(Ψ.1 : antisymmetricSubspace N)‖ ^ 2
  rw [h1, h2, one_pow, mul_one]
  rfl

end Energy

/-! ### The theorem -/

section HohenbergKohn
variable {N : ℕ} {m : ℝ} {hm : 0 < m}

/-- Some spin component of a state is nonzero on a set of positive measure. -/
lemma ElectronState.exists_measure_ne_zero (Ψ : ElectronState N m hm) :
    ∃ s, volume {x | Ψ.wave s x ≠ 0} ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h1 : ‖Ψ.wave‖ = 1 := Ψ.2
  have h2 : Ψ.wave = 0 := PiLp.ext fun s => (Lp.eq_zero_iff_ae_eq_zero).2 (ae_iff.2 (hcon s))
  rw [h2, norm_zero] at h1
  exact zero_ne_one h1

/-- **Two potentials with a common ground state have the same nuclei.** If one state of `N ≥ 1`
electrons is a ground state in both potentials, subtracting the two Schrödinger equations shows that
`Σ_i (v - w)(x_i)` is constant where the state does not vanish, a set of positive measure. -/
theorem ElectronState.chargeMeasure_eq_of_common_groundState (hN : 0 < N)
    {Ψ : ElectronState N m hm} {c c' : ℝ} {nuclei nuclei' : Finset (Space 3 × ℝ)}
    (h : Ψ.IsCoulombGroundState c nuclei) (h' : Ψ.IsCoulombGroundState c' nuclei') :
    chargeMeasure nuclei = chargeMeasure nuclei' := by
  obtain ⟨s, hs⟩ := Ψ.exists_measure_ne_zero
  have comp : ∀ {d : ℝ} {n : Finset (Space 3 × ℝ)}, Ψ.IsCoulombGroundState d n →
      (molecularSystem N m hm ∅).kineticOperator.closure ⟨Ψ.wave s, Ψ.wave_mem s⟩
        + (molecularSystem N m hm n).potentialOperator
            ⟨Ψ.wave s, mem_potential_domain m hm n ∅ (Ψ.wave_mem s)⟩
        = (groundStateEnergy N m hm n : ℂ) • Ψ.wave s := fun {d n} hd =>
    (antisymmetricHamiltonianClosed_apply_component Ψ n s).symm.trans
      (congrArg (fun Φ : antisymmetricSubspace N => (Φ : ElectronSpace N) s) hd.hamiltonian_apply)
  set E := groundStateEnergy N m hm nuclei
  set E' := groundStateEnergy N m hm nuclei'
  have hsub : (molecularSystem N m hm nuclei).potentialOperator
        ⟨Ψ.wave s, mem_potential_domain m hm nuclei ∅ (Ψ.wave_mem s)⟩
      - (molecularSystem N m hm nuclei').potentialOperator
        ⟨Ψ.wave s, mem_potential_domain m hm nuclei' ∅ (Ψ.wave_mem s)⟩
      = ((E - E' : ℝ) : ℂ) • Ψ.wave s := by
    rw [Complex.ofReal_sub, sub_smul, ← comp h, ← comp h']
    abel
  have hae : ∀ᵐ x, Ψ.wave s x ≠ 0 → ∑ i, (coulombPotential 0 nuclei (electronPos x i)
      - coulombPotential 0 nuclei' (electronPos x i)) = E - E' := by
    have h1 := SpaceDHilbertSpace.mulOperator_apply_ae (μ := volume)
      (f := Complex.ofReal ∘ (molecularSystem N m hm nuclei).potential)
      ⟨Ψ.wave s, mem_potential_domain m hm nuclei ∅ (Ψ.wave_mem s)⟩
    have h2 := SpaceDHilbertSpace.mulOperator_apply_ae (μ := volume)
      (f := Complex.ofReal ∘ (molecularSystem N m hm nuclei').potential)
      ⟨Ψ.wave s, mem_potential_domain m hm nuclei' ∅ (Ψ.wave_mem s)⟩
    have h3 := Lp.coeFn_sub ((molecularSystem N m hm nuclei).potentialOperator
        ⟨Ψ.wave s, mem_potential_domain m hm nuclei ∅ (Ψ.wave_mem s)⟩)
      ((molecularSystem N m hm nuclei').potentialOperator
        ⟨Ψ.wave s, mem_potential_domain m hm nuclei' ∅ (Ψ.wave_mem s)⟩)
    rw [hsub] at h3
    filter_upwards [h1, h2, h3, Lp.coeFn_smul ((E - E' : ℝ) : ℂ) (Ψ.wave s)] with x h1 h2 h3 h4 hx
    have h5 : ((E - E' : ℝ) : ℂ) * Ψ.wave s x
        = (molecularCoulombPotential nuclei x : ℂ) * Ψ.wave s x
          - (molecularCoulombPotential nuclei' x : ℂ) * Ψ.wave s x :=
      h4.symm.trans (h3.trans (congrArg₂ (· - ·) h1 h2))
    have h6 : ((E - E' : ℝ) : ℂ)
        = ((molecularCoulombPotential nuclei x - molecularCoulombPotential nuclei' x : ℝ) : ℂ) := by
      refine mul_right_cancel₀ hx (h5.trans ?_)
      push_cast; ring
    rw [Complex.ofReal_injective h6, molecularCoulombPotential_eq_add nuclei,
      molecularCoulombPotential_eq_add nuclei', Finset.sum_sub_distrib]
    simp only [coulombPotential, zero_add]
    ring
  refine (sum_coulombPotential_rigidity hN (K := E - E') (c := 0) (c' := 0) fun h0 => hs ?_).2
  refine measure_mono_null (fun x hx => ?_) (measure_union_null h0 (ae_iff.1 hae))
  by_cases hK : ∑ i, (coulombPotential 0 nuclei (electronPos x i)
      - coulombPotential 0 nuclei' (electronPos x i)) = E - E'
  · exact Or.inl hK
  · exact Or.inr fun hall => hK (hall hx)

/-- **The strict variational inequality for Coulomb potentials.** If the charge measures differ, a
ground state of the second potential lies strictly above the ground-state energy of the first.
Neither ground state is assumed unique. -/
theorem ElectronState.coulombGroundEnergy_lt_of_chargeMeasure_ne (hN : 0 < N)
    {Φ : ElectronState N m hm} {c c' : ℝ} {nuclei nuclei' : Finset (Space 3 × ℝ)}
    (h : Φ.IsCoulombGroundState c' nuclei') (hne : chargeMeasure nuclei ≠ chargeMeasure nuclei') :
    coulombGroundEnergy N m hm c nuclei < Φ.coulombEnergy c nuclei :=
  lt_of_le_of_ne (ciInf_le (bddBelow_coulombEnergy c nuclei) Φ) fun heq =>
    hne (chargeMeasure_eq_of_common_groundState hN (c := c) heq.symm h)

/-- The data of `HohenbergKohnUniqueness` for a state in a Coulomb potential: its density, its
energy, and `⟪Ψ, (T + V_ee) Ψ⟫`. -/
noncomputable def ElectronState.groundStateData (Ψ : ElectronState N m hm) (c : ℝ)
    (nuclei : Finset (Space 3 × ℝ)) : GroundStateData (coulombPotential c nuclei) volume where
  n := Ψ.density
  E := Ψ.coulombEnergy c nuclei
  F := Ψ.internalEnergy
  decomp := by
    rw [ElectronState.coulombEnergy]
    congr 1
    exact integral_congr_ae (.of_forall fun r => mul_comm _ _)

/-- **Hohenberg and Kohn for Coulomb potentials.** Let `Ψ` and `Φ` be ground states of `N ≥ 1`
electrons in the potentials `c - Σ_p Z_p / |r - R_p|` and `c' - Σ_p Z'_p / |r - R'_p|`. If their
densities agree almost everywhere, the nuclear charge measures agree. Ground states need not be
unique; that they exist is the hypothesis. -/
theorem hohenberg_kohn_coulomb (hN : 0 < N) {Ψ Φ : ElectronState N m hm} {c c' : ℝ}
    {nuclei nuclei' : Finset (Space 3 × ℝ)} (hΨ : Ψ.IsCoulombGroundState c nuclei)
    (hΦ : Φ.IsCoulombGroundState c' nuclei') (hd : Ψ.density =ᵐ[volume] Φ.density) :
    chargeMeasure nuclei = chargeMeasure nuclei' := by
  by_contra hne
  have h1 := ElectronState.coulombGroundEnergy_lt_of_chargeMeasure_ne hN (c := c) hΦ hne
  have h2 := ElectronState.coulombGroundEnergy_lt_of_chargeMeasure_ne hN (c := c') hΨ (Ne.symm hne)
  have hcross : ∀ (Ψ : ElectronState N m hm) (d : ℝ) (n : Finset (Space 3 × ℝ)),
      Ψ.coulombEnergy d n = Ψ.internalEnergy + ∫ r, coulombPotential d n r * Ψ.density r :=
    fun Ψ d n => (Ψ.groundStateData d n).decomp
  rw [← hΨ, hcross Φ] at h1
  rw [← hΦ, hcross Ψ] at h2
  exact hohenberg_kohn_uniqueness (Ψ.groundStateData c nuclei) (Φ.groundStateData c' nuclei')
    (electronDensity_eq_of_ae_eq hd) h1 h2

/-- **The density fixes the potential up to a constant.** Under the hypotheses of
`hohenberg_kohn_coulomb` the two potentials differ by `c - c'` at every point (at a nucleus with the
convention of `coulombPotential`). -/
theorem hohenberg_kohn_coulomb_potential (hN : 0 < N) {Ψ Φ : ElectronState N m hm} {c c' : ℝ}
    {nuclei nuclei' : Finset (Space 3 × ℝ)} (hΨ : Ψ.IsCoulombGroundState c nuclei)
    (hΦ : Φ.IsCoulombGroundState c' nuclei') (hd : Ψ.density =ᵐ[volume] Φ.density) (r : Space 3) :
    coulombPotential c nuclei r - coulombPotential c' nuclei' r = c - c' :=
  coulombPotential_sub_of_chargeMeasure_eq (hohenberg_kohn_coulomb hN hΨ hΦ hd) c c' r

/-- **The density fixes the energy up to the same constant.** Under the hypotheses of
`hohenberg_kohn_coulomb` the ground-state energies differ by `N (c - c')`. -/
theorem hohenberg_kohn_coulomb_energy (hN : 0 < N) {Ψ Φ : ElectronState N m hm} {c c' : ℝ}
    {nuclei nuclei' : Finset (Space 3 × ℝ)} (hΨ : Ψ.IsCoulombGroundState c nuclei)
    (hΦ : Φ.IsCoulombGroundState c' nuclei') (hd : Ψ.density =ᵐ[volume] Φ.density) :
    coulombGroundEnergy N m hm c nuclei - coulombGroundEnergy N m hm c' nuclei' = N * (c - c') := by
  have h := hohenberg_kohn_coulomb hN hΨ hΦ hd
  rw [coulombGroundEnergy_congr c h, coulombGroundEnergy_eq, coulombGroundEnergy_eq]
  ring

/-- **Ground-state densities and nuclei.** Let `Ψ` be a ground state of `N ≥ 1` electrons in the
potential `c - Σ_p Z_p / |r - R_p|`. A second potential has a ground state with the same density
exactly when it has the same nuclear charge measure. The constants play no part. -/
theorem hohenberg_kohn_coulomb_iff (hN : 0 < N) {Ψ : ElectronState N m hm} {c c' : ℝ}
    {nuclei nuclei' : Finset (Space 3 × ℝ)} (hΨ : Ψ.IsCoulombGroundState c nuclei) :
    (∃ Φ : ElectronState N m hm, Φ.IsCoulombGroundState c' nuclei' ∧
      Ψ.density =ᵐ[volume] Φ.density) ↔ chargeMeasure nuclei = chargeMeasure nuclei' := by
  refine ⟨fun ⟨Φ, hΦ, hd⟩ => hohenberg_kohn_coulomb hN hΨ hΦ hd, fun h => ⟨Ψ, ?_, .rfl⟩⟩
  have h1 : Ψ.IsCoulombGroundState (c' + (c - c')) nuclei := by
    rwa [show c' + (c - c') = c by ring]
  have h2 := (ElectronState.isCoulombGroundState_add_const_iff (c - c')).1 h1
  rw [ElectronState.IsCoulombGroundState, ElectronState.coulombEnergy,
    ← coulombPotential_congr c' h, ← coulombGroundEnergy_congr c' h]
  exact h2

end HohenbergKohn

/-! ### One electron and one nucleus: a ground state exists -/

section OneElectron
open scoped SchwartzMap LineDeriv
variable {d : ℕ}

/-- The function `exp (-κ |x - a|)`. -/
private noncomputable def expWave (κ : ℝ) (a x : Space d) : ℝ := Real.exp (-κ * ‖x - a‖)

private lemma expWave_pos (κ : ℝ) (a x : Space d) : 0 < expWave κ a x := Real.exp_pos _

private lemma expWave_le_one {κ : ℝ} (hκ : 0 < κ) (a x : Space d) : expWave κ a x ≤ 1 :=
  Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hκ.le (norm_nonneg (x - a))])

private lemma continuous_expWave (κ : ℝ) (a : Space d) : Continuous (expWave κ a) := by
  unfold expWave; fun_prop

private lemma hasLineDerivAt_norm_sub {a x : Space d} (hx : x ≠ a) (i : Fin d) :
    HasLineDerivAt ℝ (fun y => ‖y - a‖) ((x - a) i / ‖x - a‖) x (Space.basis i) := by
  have hne : ‖x - a‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hx)
  have h0 : HasDerivAt (fun t : ℝ => x + t • Space.basis i - a) (Space.basis i) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (Space.basis i)).const_add x).sub_const a
  have h1 := h0.norm_sq.sqrt (by simpa using hne)
  have h2 : (fun t : ℝ => Real.sqrt (‖x + t • Space.basis i - a‖ ^ 2))
      = fun t : ℝ => ‖x + t • Space.basis i - a‖ := by
    funext t; exact Real.sqrt_sq (norm_nonneg _)
  rw [h2] at h1
  refine HasDerivAt.congr_deriv h1 ?_
  simp only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg _), Space.inner_basis]
  field_simp

private lemma hasLineDerivAt_coord (a x : Space d) (i : Fin d) :
    HasLineDerivAt ℝ (fun y => (y - a) i) 1 x (Space.basis i) := by
  have h : (fun t : ℝ => (x + t • Space.basis i - a) i) = fun t : ℝ => (x - a) i + t := by
    funext t
    simp only [Space.sub_apply, Space.add_apply, Space.smul_apply, Space.basis_self, mul_one]
    ring
  show HasDerivAt (fun t : ℝ => (x + t • Space.basis i - a) i) 1 0
  rw [h]
  exact (hasDerivAt_id (0 : ℝ)).const_add _

private lemma hasLineDerivAt_expWave (κ : ℝ) {a x : Space d} (hx : x ≠ a) (i : Fin d) :
    HasLineDerivAt ℝ (expWave κ a) (-κ * ((x - a) i / ‖x - a‖ * expWave κ a x)) x
      (Space.basis i) := by
  have h := (HasDerivAt.const_mul (-κ) (hasLineDerivAt_norm_sub hx i)).exp
  refine HasDerivAt.congr_deriv h ?_
  simp only [zero_smul, add_zero, expWave]; ring

private lemma hasLineDerivAt_radial_expWave (κ : ℝ) {a x : Space d} (hx : x ≠ a) (i : Fin d) :
    HasLineDerivAt ℝ (fun y => (y - a) i / ‖y - a‖ * expWave κ a y)
      (((1 - ((x - a) i / ‖x - a‖) ^ 2) * ‖x - a‖⁻¹ - κ * ((x - a) i / ‖x - a‖) ^ 2)
        * expWave κ a x) x (Space.basis i) := by
  have hne : ‖x - a‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hx)
  have h := (HasDerivAt.div (hasLineDerivAt_coord a x i) (hasLineDerivAt_norm_sub hx i)
    (by simpa using hne)).mul (hasLineDerivAt_expWave κ hx i)
  refine HasDerivAt.congr_deriv h ?_
  simp only [zero_smul, add_zero, Pi.div_apply]
  field_simp
  ring

private lemma integrable_inv_norm_mul (hd : d = 3) (a : Space d) (f : 𝓢(Space d, ℂ)) :
    Integrable fun x => ‖x - a‖⁻¹ * ‖f x‖ := by
  subst hd
  set M := SchwartzMap.seminorm ℂ 0 0 f
  have hnear := (integrable_coulombNear_sq.comp_sub_right a).const_mul M
  have hf : Integrable fun x => ‖f x‖ := f.integrable.norm
  refine (hf.add hnear).mono' ?_ (.of_forall fun x => ?_)
  · exact ((by fun_prop : Continuous fun x : Space 3 => ‖x - a‖).measurable.inv.mul
      f.continuous.norm.measurable).aestronglyMeasurable
  have hM : ‖f x‖ ≤ M := SchwartzMap.norm_le_seminorm ℂ f x
  have hf0 : 0 ≤ ‖f x‖ := norm_nonneg _
  rw [Real.norm_of_nonneg (by positivity)]
  show _ ≤ ‖f x‖ + M * (if ‖x - a‖ ≤ 1 then ‖x - a‖ ^ (-2 : ℝ) else 0)
  split_ifs with h
  · have h1 : ‖x - a‖ ^ (-2 : ℝ) = ‖x - a‖⁻¹ ^ 2 ∨ ‖x - a‖ = 0 := by
      rcases (norm_nonneg (x - a)).eq_or_lt with h0 | h0
      · exact Or.inr h0.symm
      · left
        rw [Real.rpow_neg h0.le, Real.rpow_two, inv_pow]
    rcases h1 with h1 | h1
    · rw [h1]
      have hs : 0 ≤ ‖x - a‖⁻¹ := by positivity
      nlinarith [mul_nonneg hf0 (sq_nonneg (‖x - a‖⁻¹ - 1)), mul_nonneg hf0 hs,
        mul_le_mul_of_nonneg_right hM (sq_nonneg ‖x - a‖⁻¹)]
    · rw [h1]
      have : 0 ≤ (0 : ℝ) ^ (-2 : ℝ) := Real.rpow_nonneg le_rfl _
      have hM0 : 0 ≤ M := hf0.trans hM
      simp only [inv_zero, zero_mul]
      positivity
  · have h1 : ‖x - a‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (not_le.1 h).le
    nlinarith

/-- Integration by parts against a Schwartz function for a function with one bad point. -/
private lemma integral_smul_lineDeriv_eq (hd : d = 3) (a : Space d) (i : Fin d)
    {w D : Space d → ℝ} (hw : ∀ x, x ≠ a → HasLineDerivAt ℝ w (D x) x (Space.basis i))
    (hwm : Measurable w) (hDm : Measurable D) {C : ℝ} (hwb : ∀ x, |w x| ≤ C)
    (hDb : ∀ x, |D x| ≤ C * (1 + ‖x - a‖⁻¹)) (f : 𝓢(Space d, ℂ)) :
    (∫ x, w x • (∂_{Space.basis i} f : 𝓢(Space d, ℂ)) x) = -∫ x, D x • f x := by
  classical
  obtain ⟨j, hji⟩ : ∃ j : Fin d, j ≠ i := by
    subst hd; exact exists_ne i
  set U := {x : Space d | x j ≠ a j} with hU
  have hae : ∀ᵐ x : Space d, x ∈ U :=
    (space_pi_measurePreserving (d := d)).quasiMeasurePreserving.ae
      (p := fun y => y j ≠ a j) (Measure.ae_eval_ne (fun _ : Fin d => (volume : Measure ℝ)) j (a j))
  set W := U.indicator w with hW
  set D' := U.indicator D with hD'
  have hw' : W =ᵐ[volume] w := hae.mono fun _ hx => Set.indicator_of_mem hx _
  have hd' : D' =ᵐ[volume] D := hae.mono fun _ hx => Set.indicator_of_mem hx _
  have jet : ∀ x, HasLineDerivAt ℝ W (D' x) x (Space.basis i) := by
    intro x
    have stay : ∀ t : ℝ, x + t • Space.basis i ∈ U ↔ x ∈ U := by
      intro t
      simp [hU, Space.basis_apply, hji.symm]
    by_cases h : x ∈ U
    · have hxa : x ≠ a := fun e => h (by rw [e])
      have := hw x hxa
      simpa [HasLineDerivAt, hW, hD', Set.indicator, stay, h] using this
    · simp [HasLineDerivAt, hW, hD', stay, h, hasDerivAt_const]
  have bddInt : ∀ g : 𝓢(Space d, ℂ), Integrable fun x => w x • g x := fun g =>
    g.integrable.bdd_smul C hwm.aestronglyMeasurable (.of_forall hwb)
  have hDint : Integrable fun x => D x • f x := by
    refine ((f.integrable.norm.add (integrable_inv_norm_mul hd a f)).const_mul C).mono'
      (hDm.aestronglyMeasurable.smul f.continuous.aestronglyMeasurable) (.of_forall fun x => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right (hDb x) (norm_nonneg _)).trans_eq ?_
    show _ = C * (‖f x‖ + ‖x - a‖⁻¹ * ‖f x‖)
    ring
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.lsmul ℝ ℝ) (μ := (volume : Measure (Space d))) (f := W) (f' := D')
    (g := f) (g' := (∂_{Space.basis i} f : 𝓢(Space d, ℂ))) (v := Space.basis i)
    (hDint.congr (hd'.mono fun x hx => congrArg (· • f x) hx.symm))
    ((bddInt (∂_{Space.basis i} f)).congr (hw'.mono fun x hx =>
      congrArg (· • (∂_{Space.basis i} f : 𝓢(Space d, ℂ)) x) hx.symm))
    ((bddInt f).congr (hw'.mono fun x hx => congrArg (· • f x) hx.symm))
    (fun x _ => jet x) (fun x _ => by
      rw [SchwartzMap.lineDerivOp_apply]
      exact f.differentiableAt.lineDifferentiableAt.hasLineDerivAt)
  exact (integral_congr_ae (hw'.mono fun x hx =>
      congrArg (· • (∂_{Space.basis i} f : 𝓢(Space d, ℂ)) x) hx.symm)).trans
    (h.trans (congrArg Neg.neg (integral_congr_ae (hd'.mono fun x hx =>
      congrArg (· • f x) hx))))

private lemma abs_coord_div_le (a x : Space d) (i : Fin d) : |(x - a) i / ‖x - a‖| ≤ 1 := by
  rw [abs_div, abs_norm]
  exact div_le_one_of_le₀ (Space.abs_eval_le_norm _ _) (norm_nonneg _)

/-- `Δ e^{-κ r} = (κ² - 2 κ / r) e^{-κ r}` in the weak sense in three dimensions. -/
private lemma integral_expWave_laplacian (hd : d = 3) {κ : ℝ} (hκ : 0 < κ) (a : Space d)
    (f : 𝓢(Space d, ℂ)) :
    (∫ x, expWave κ a x • (∑ i : Fin d, ∂_{Space.basis i} (∂_{Space.basis i} f) : 𝓢(Space d, ℂ)) x)
      = ∫ x, ((κ ^ 2 - 2 * κ * ‖x - a‖⁻¹) * expWave κ a x) • f x := by
  have hem : Measurable (expWave κ a) := (continuous_expWave κ a).measurable
  have hnm : Measurable fun x : Space d => ‖x - a‖ :=
    (by fun_prop : Continuous fun x : Space d => ‖x - a‖).measurable
  have hcm : ∀ i, Measurable fun x : Space d => (x - a) i / ‖x - a‖ := fun i =>
    (by fun_prop : Continuous fun x : Space d => (x - a) i).measurable.div hnm
  have he : ∀ x, |expWave κ a x| ≤ 1 := fun x => by
    rw [abs_of_pos (expWave_pos κ a x)]; exact expWave_le_one hκ a x
  have hq : ∀ i x, ((x - a) i / ‖x - a‖) ^ 2 ≤ 1 := fun i x =>
    (sq_le_one_iff_abs_le_one _).2 (abs_coord_div_le a x i)
  have hinv : ∀ x : Space d, 0 ≤ ‖x - a‖⁻¹ := fun x => by positivity
  have bddInt : ∀ g : 𝓢(Space d, ℂ), Integrable fun x => expWave κ a x • g x := fun g =>
    g.integrable.bdd_smul 1 hem.aestronglyMeasurable (.of_forall he)
  set D : Fin d → Space d → ℝ := fun i x =>
    ((1 - ((x - a) i / ‖x - a‖) ^ 2) * ‖x - a‖⁻¹ - κ * ((x - a) i / ‖x - a‖) ^ 2)
      * expWave κ a x with hD
  have hDm : ∀ i, Measurable (D i) := fun i =>
    (((measurable_const.sub ((hcm i).pow_const 2)).mul hnm.inv).sub
      (((hcm i).pow_const 2).const_mul κ)).mul hem
  have hDb : ∀ i x, |D i x| ≤ (1 + κ) * (1 + ‖x - a‖⁻¹) := by
    intro i x
    have h1 : 0 ≤ ((x - a) i / ‖x - a‖) ^ 2 := sq_nonneg _
    have h2 := hq i x
    have h3 := hinv x
    rw [hD]
    beta_reduce
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (he x)).trans (abs_le.2 ⟨?_, ?_⟩)
    · nlinarith [mul_nonneg (sub_nonneg.2 h2) h3, mul_nonneg hκ.le (sub_nonneg.2 h2),
        mul_nonneg hκ.le h3]
    · nlinarith [mul_nonneg h1 h3, mul_nonneg hκ.le h1, mul_nonneg hκ.le h3]
  have hDi : ∀ i, Integrable fun x => D i x • f x := fun i => by
    refine ((f.integrable.norm.add (integrable_inv_norm_mul hd a f)).const_mul (1 + κ)).mono'
      ((hDm i).aestronglyMeasurable.smul f.continuous.aestronglyMeasurable)
      (.of_forall fun x => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right (hDb i x) (norm_nonneg _)).trans_eq ?_
    show _ = (1 + κ) * (‖f x‖ + ‖x - a‖⁻¹ * ‖f x‖)
    ring
  have step : ∀ i, (∫ x, expWave κ a x • (∂_{Space.basis i} (∂_{Space.basis i} f) :
      𝓢(Space d, ℂ)) x) = ∫ x, (-κ) • (D i x • f x) := by
    intro i
    have hA := integral_smul_lineDeriv_eq hd a i (C := 1 + κ)
      (fun x hx => hasLineDerivAt_expWave κ hx i) hem (((hcm i).mul hem).const_mul (-κ))
      (fun x => (he x).trans (by linarith)) (fun x => by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos hκ]
        have h1 : |(x - a) i / ‖x - a‖| * |expWave κ a x| ≤ 1 :=
          (mul_le_mul (abs_coord_div_le a x i) (he x) (abs_nonneg _) zero_le_one).trans_eq
            (one_mul 1)
        nlinarith [hinv x, mul_nonneg hκ.le (hinv x), mul_le_mul_of_nonneg_left h1 hκ.le])
      (∂_{Space.basis i} f)
    have hB := integral_smul_lineDeriv_eq hd a i (C := 1 + κ)
      (fun x hx => hasLineDerivAt_radial_expWave κ hx i) ((hcm i).mul hem) (hDm i)
      (fun x => by
        rw [abs_mul]
        exact (mul_le_mul (abs_coord_div_le a x i) (he x) (abs_nonneg _) zero_le_one).trans
          (by linarith))
      (hDb i) f
    rw [hA]
    have e : ∀ x, (-κ * ((x - a) i / ‖x - a‖ * expWave κ a x)) • (∂_{Space.basis i} f :
        𝓢(Space d, ℂ)) x = (-κ) • (((x - a) i / ‖x - a‖ * expWave κ a x) •
          (∂_{Space.basis i} f : 𝓢(Space d, ℂ)) x) := fun x => mul_smul _ _ _
    simp_rw [e]
    rw [integral_smul, hB, integral_smul, smul_neg, neg_neg]
  have hsum : ∀ x, expWave κ a x • (∑ i : Fin d, ∂_{Space.basis i} (∂_{Space.basis i} f) :
      𝓢(Space d, ℂ)) x = ∑ i, expWave κ a x • (∂_{Space.basis i} (∂_{Space.basis i} f) :
        𝓢(Space d, ℂ)) x := fun x => by
    rw [_root_.sum_apply, Finset.smul_sum]
  simp_rw [hsum]
  rw [integral_finsetSum _ fun i _ => bddInt _, Finset.sum_congr rfl fun i _ => step i,
    ← integral_finsetSum (f := fun i x => (-κ) • (D i x • f x)) _ fun i _ => (hDi i).smul (-κ)]
  have hnt : Nontrivial (Space d) := by
    subst hd; infer_instance
  have hne : ∀ᵐ x : Space d, x ≠ a := Measure.ae_ne volume a
  refine integral_congr_ae (hne.mono fun x hx => ?_)
  have hr : ‖x - a‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hx)
  have hunit : ∑ i, ((x - a) i / ‖x - a‖) ^ 2 = 1 := by
    simp_rw [div_pow, ← Finset.sum_div]
    rw [← Space.norm_sq_eq, div_self (pow_ne_zero 2 hr)]
  show ∑ i, (-κ) • (D i x • f x) = _
  rw [← Finset.smul_sum, ← Finset.sum_smul, smul_smul]
  congr 1
  have hd' : (d : ℝ) = 3 := by rw [hd]; norm_num
  simp only [hD]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hunit, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hd']
  ring

/-- `(k Δ - Z / r) e^{-κ r} = k κ² e^{-κ r}` in the weak sense in three dimensions, if
`2 k κ = -Z`. -/
private lemma integral_expWave_schrodinger (hd : d = 3) {κ : ℝ} (hκ : 0 < κ) (a : Space d)
    (f : 𝓢(Space d, ℂ)) {k Z : ℝ} (hk : 2 * k * κ = -Z) :
    (∫ x, (k • (expWave κ a x • (∑ i : Fin d, ∂_{Space.basis i} (∂_{Space.basis i} f) :
        𝓢(Space d, ℂ)) x) + (-Z) • (expWave κ a x • (‖x - a‖⁻¹ • f x))))
      = ((k * κ ^ 2 : ℝ) : ℂ) * ∫ x, expWave κ a x • f x := by
  have hem : Measurable (expWave κ a) := (continuous_expWave κ a).measurable
  have he : ∀ x, |expWave κ a x| ≤ 1 := fun x => by
    rw [abs_of_pos (expWave_pos κ a x)]; exact expWave_le_one hκ a x
  have i1 : ∀ g : 𝓢(Space d, ℂ), Integrable fun x => expWave κ a x • g x := fun g =>
    g.integrable.bdd_smul 1 hem.aestronglyMeasurable (.of_forall he)
  have hnm : Measurable fun x : Space d => ‖x - a‖ :=
    (by fun_prop : Continuous fun x : Space d => ‖x - a‖).measurable
  have i0 : Integrable fun x => ‖x - a‖⁻¹ • f x := by
    refine (integrable_inv_norm_mul hd a f).mono'
      (hnm.inv.aestronglyMeasurable.smul f.continuous.aestronglyMeasurable)
      (.of_forall fun x => ?_)
    rw [norm_smul, norm_inv, norm_norm]
  have i2 : Integrable fun x => expWave κ a x • (‖x - a‖⁻¹ • f x) := by
    refine i0.norm.mono' (hem.aestronglyMeasurable.smul i0.aestronglyMeasurable)
      (.of_forall fun x => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (he x)
  have i3 : Integrable fun x => k • (((κ ^ 2 - 2 * κ * ‖x - a‖⁻¹) * expWave κ a x) • f x) := by
    have h := ((i1 f).smul (κ ^ 2)).sub (i2.smul (2 * κ))
    refine (h.smul k).congr (.of_forall fun x => ?_)
    simp only [Pi.smul_apply, Pi.sub_apply, Complex.real_smul]
    push_cast
    ring
  have i4 := (i1 (∑ i : Fin d, ∂_{Space.basis i} (∂_{Space.basis i} f))).smul k
  have i5 : Integrable fun x => (-Z) • (expWave κ a x • (‖x - a‖⁻¹ • f x)) := i2.smul (-Z)
  refine (integral_add i4 i5).trans ?_
  have e1 := (integral_smul k _).trans (congrArg (k • ·) (integral_expWave_laplacian hd hκ a f))
  refine (congrArg (· + ∫ x, (-Z) • (expWave κ a x • (‖x - a‖⁻¹ • f x))) e1).trans ?_
  rw [← integral_smul, ← integral_add i3 i5, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Complex.real_smul, ← hk]
  push_cast
  ring

/-- `e^{-κ r}` is square integrable in three dimensions. -/
private lemma memLp_expWave (hd : d = 3) {κ : ℝ} (hκ : 0 < κ) (a : Space d) :
    MemLp (fun x => (expWave κ a x : ℂ)) 2 volume := by
  subst hd
  have hc : Continuous fun x => (expWave κ a x : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_expWave κ a)
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  have h : Integrable (fun x : Space 3 => Real.exp (-(2 * κ) * ‖x‖)) := by
    rw [integrable_fun_norm_addHaar (μ := volume) (f := fun r : ℝ => Real.exp (-(2 * κ) * r)),
      show Module.finrank ℝ (Space 3) = 3 by simp]
    have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 2) (b := 2 * κ)
      (by norm_num) one_pos (by positivity)
    refine h1.congr_fun (fun y hy => ?_) measurableSet_Ioi
    simp
  refine (h.comp_sub_right a).congr (.of_forall fun x => ?_)
  show Real.exp (-(2 * κ) * ‖x - a‖) = ‖(expWave κ a x : ℂ)‖ ^ 2
  rw [Complex.norm_real, Real.norm_of_nonneg (expWave_pos κ a x).le, expWave,
    ← Real.exp_natCast_mul]
  congr 1; push_cast; ring

/-- The position `R` as a point of the configuration space of one electron. -/
private noncomputable def oneCentre (R : Space 3) : Space (3 * 1) :=
  ⟨fun k => R.val ⟨(k : ℕ), by have := k.2; omega⟩⟩

private lemma norm_electronPos_one (R : Space 3) (x : Space (3 * 1)) :
    ‖electronPos x (0 : Fin 1) - R‖ = ‖x - oneCentre R‖ := by
  rw [Space.norm_eq, Space.norm_eq]
  congr 1

private lemma potential_one (R : Space 3) (Z : ℝ) (x : Space (3 * 1)) :
    molecularCoulombPotential (N := 1) {(R, Z)} x = -(Z * ‖x - oneCentre R‖⁻¹) := by
  rw [← norm_electronPos_one]
  simp [molecularCoulombPotential, div_eq_mul_inv, Finset.filter_singleton]

open SpaceDHilbertSpace QM.Schrodinger in
/-- The kinetic operator on a Schwartz function, in terms of second derivatives. -/
private lemma kineticOperator_schwartz (Q : SpaceDQuantumSystem d) (f : 𝓢(Space d, ℂ))
    (h : schwartzIncl volume f ∈ Q.kineticOperator.domain) :
    Q.kineticOperator ⟨schwartzIncl volume f, h⟩
      = schwartzIncl volume (((-((Constants.ℏ : ℝ) ^ 2 / (2 * Q.m)) : ℝ) : ℂ) •
          (∑ i : Fin d, ∂_{Space.basis i} (∂_{Space.basis i} f) : 𝓢(Space d, ℂ))) := by
  have h1 := momentumSqOperator_apply_eq f
    (by rw [SchwartzSubmodule.schwartzEquiv_apply_coe]; exact h)
  simp only [SchwartzSubmodule.schwartzEquiv_apply_coe] at h1
  have h2 : (∑ i, momentumCLM i (momentumCLM i f)) = ((-(Constants.ℏ : ℝ) ^ 2 : ℝ) : ℂ) •
      (∑ i : Fin d, ∂_{Space.basis i} (∂_{Space.basis i} f) : 𝓢(Space d, ℂ)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [momentumCLM_eq_smul_lineDeriv i f, map_smul, momentumCLM_eq_smul_lineDeriv, smul_smul]
    congr 1
    push_cast
    linear_combination ((Constants.ℏ : ℝ) : ℂ) ^ 2 * Complex.I_sq
  show (Complex.ofReal (2 * Q.m)⁻¹ : ℂ) • momentumSqOperator ⟨_, h⟩ = _
  rw [h1, h2, ← map_smul, smul_smul]
  congr 2
  push_cast
  ring

open SpaceDHilbertSpace QM.Schrodinger in
/-- The Hamiltonian on a Schwartz function, almost everywhere. -/
private lemma hamiltonianOperator_schwartz_ae (Q : SpaceDQuantumSystem d) (f : 𝓢(Space d, ℂ))
    (h : schwartzIncl volume f ∈ Q.hamiltonianOperator.domain) :
    (Q.hamiltonianOperator ⟨schwartzIncl volume f, h⟩ : SpaceDHilbertSpace d) =ᵐ[volume]
      fun x => ((-((Constants.ℏ : ℝ) ^ 2 / (2 * Q.m)) : ℝ) : ℂ) *
        (∑ i : Fin d, ∂_{Space.basis i} (∂_{Space.basis i} f) : 𝓢(Space d, ℂ)) x
          + (Q.potential x : ℂ) * f x := by
  have hf : (schwartzIncl volume f : Space d → ℂ) =ᵐ[volume] f :=
    SchwartzMap.coeFn_toLp f (p := 2) (by norm_num) volume
  have h1 := SchwartzMap.coeFn_toLp (((-((Constants.ℏ : ℝ) ^ 2 / (2 * Q.m)) : ℝ) : ℂ) •
    (∑ i : Fin d, ∂_{Space.basis i} (∂_{Space.basis i} f) : 𝓢(Space d, ℂ))) (p := 2)
    (by norm_num) volume
  have h2 := mulOperator_apply_ae (μ := volume) (f := Complex.ofReal ∘ Q.potential)
    ⟨schwartzIncl volume f, h.2⟩
  have hk := kineticOperator_schwartz Q f h.1
  have h3 := Lp.coeFn_add (Q.kineticOperator ⟨schwartzIncl volume f, h.1⟩ : SpaceDHilbertSpace d)
    (Q.potentialOperator ⟨schwartzIncl volume f, h.2⟩)
  have h4 : (Q.kineticOperator ⟨schwartzIncl volume f, h.1⟩ : SpaceDHilbertSpace d) =ᵐ[volume]
      (((-((Constants.ℏ : ℝ) ^ 2 / (2 * Q.m)) : ℝ) : ℂ) •
        (∑ i : Fin d, ∂_{Space.basis i} (∂_{Space.basis i} f) : 𝓢(Space d, ℂ)) :
          𝓢(Space d, ℂ)) := by
    rw [hk]; exact h1
  filter_upwards [h3, h4, h2, hf] with x h3 h4 h2 h5
  refine h3.trans (congrArg₂ (· + ·) h4 (h2.trans ?_))
  exact congrArg (fun z => (Q.potential x : ℂ) * z) h5

open SpaceDHilbertSpace in
/-- The weak Schrödinger equation of `e^{-κ r}` in three dimensions, for a system whose potential is
`-Z / r` and `ℏ² κ = m Z`. -/
private lemma inner_expWave_hamiltonian (hd : d = 3) (Q : SpaceDQuantumSystem d) (a : Space d)
    {Z κ : ℝ} (hQ : ∀ x, Q.potential x = -(Z * ‖x - a‖⁻¹)) (hκ : 0 < κ)
    (hκZ : (Constants.ℏ : ℝ) ^ 2 * κ = Q.m * Z) (f : 𝓢(Space d, ℂ))
    (hφ : schwartzIncl volume f ∈ Q.hamiltonianOperator.domain) :
    inner ℂ (((-((Constants.ℏ : ℝ) ^ 2 * κ ^ 2 / (2 * Q.m)) : ℝ) : ℂ) •
        (memLp_expWave hd hκ a).toLp _) (schwartzIncl volume f)
      = inner ℂ ((memLp_expWave hd hκ a).toLp _)
          (Q.hamiltonianOperator ⟨schwartzIncl volume f, hφ⟩) := by
  have hm : 0 < Q.m := Q.m_pos
  set ψ := (memLp_expWave hd hκ a).toLp _
  have hψ : ψ =ᵐ[volume] fun x => (expWave κ a x : ℂ) := MemLp.coeFn_toLp _
  have hH := hamiltonianOperator_schwartz_ae Q f hφ
  set k : ℝ := -((Constants.ℏ : ℝ) ^ 2 / (2 * Q.m)) with hk
  have hf : (schwartzIncl volume f : Space d → ℂ) =ᵐ[volume] f :=
    SchwartzMap.coeFn_toLp f (p := 2) (by norm_num) volume
  have hconj : ∀ (r : ℝ) (z : ℂ), inner ℂ (r : ℂ) z = r • z := fun r z => by
    rw [RCLike.inner_apply, Complex.conj_ofReal, Complex.real_smul, mul_comm]
  have hL : inner ℂ ψ (schwartzIncl volume f) = ∫ x, expWave κ a x • f x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hψ, hf] with x h1 h2
    rw [h1, h2, hconj]
  have hR : inner ℂ ψ (Q.hamiltonianOperator ⟨schwartzIncl volume f, hφ⟩)
      = ∫ x, (k • (expWave κ a x • (∑ i : Fin d, ∂_{Space.basis i} (∂_{Space.basis i} f) :
          𝓢(Space d, ℂ)) x) + (-Z) • (expWave κ a x • (‖x - a‖⁻¹ • f x))) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hψ, hH] with x h1 h2
    rw [h1, h2, hconj, hQ]
    simp only [Complex.real_smul]
    push_cast
    ring
  have hkκ : 2 * k * κ = -Z := by
    rw [hk]; field_simp; linarith
  have hE : -((Constants.ℏ : ℝ) ^ 2 * κ ^ 2 / (2 * Q.m)) = k * κ ^ 2 := by rw [hk]; ring
  rw [inner_smul_left, Complex.conj_ofReal, hL, hR, hE]
  exact (integral_expWave_schrodinger hd hκ a f hkκ).symm

/-- A weak eigenvector of an operator with self-adjoint closure is an eigenvector of the closure. -/
private lemma closure_apply_of_weak {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S : H →ₗ.[ℂ] H} (hS : IsSelfAdjoint S.closure) (hcl : S.IsClosable) {e : ℂ}
    {ψ : H} (h : ∀ φ : S.domain, inner ℂ (e • ψ) (φ : H) = inner ℂ ψ (S φ)) :
    (ψ, e • ψ) ∈ S.closure.graph := by
  have h1 : ∀ y : S.closure.domain, inner ℂ (e • ψ) (y : H) = inner ℂ ψ (S.closure y) := by
    intro y
    obtain ⟨u, hu1, hu2⟩ := (LinearPMap.mem_graph_closure_iff hcl).1 (S.closure.mem_graph y)
    exact tendsto_nhds_unique (tendsto_const_nhds.inner hu1)
      ((tendsto_const_nhds.inner hu2).congr fun n => (h (u n)).symm)
  have hmem : ψ ∈ (LinearPMap.adjoint S.closure).domain :=
    LinearPMap.mem_adjoint_domain_of_exists _ ⟨_, h1⟩
  have happ : LinearPMap.adjoint S.closure ⟨ψ, hmem⟩ = e • ψ :=
    LinearPMap.adjoint_apply_eq hS.dense_domain _ h1
  have hg : (ψ, e • ψ) ∈ (LinearPMap.adjoint S.closure).graph :=
    (LinearPMap.mem_graph_iff _).2 ⟨⟨ψ, hmem⟩, rfl, happ⟩
  rwa [LinearPMap.isSelfAdjoint_def.mp hS] at hg

open SpaceDHilbertSpace in
/-- The closed one-electron Hamiltonian has an eigenvector at `-m Z² / (2 ℏ²)`. -/
private lemma exists_eigenvector_one_electron (m : ℝ) (hm : 0 < m) (R : Space 3) {Z : ℝ}
    (hZ : 0 < Z) : ∃ ψ : SpaceDHilbertSpace (3 * 1), ψ ≠ 0 ∧
      (ψ, ((-(Z ^ 2 * m / (2 * (Constants.ℏ : ℝ) ^ 2)) : ℝ) : ℂ) • ψ)
        ∈ (molecularSystem 1 m hm {(R, Z)}).hamiltonianOperator.closure.graph := by
  have hℏ : 0 < (Constants.ℏ : ℝ) := Constants.ℏ_pos
  set κ : ℝ := m * Z / (Constants.ℏ : ℝ) ^ 2 with hκdef
  have hκ : 0 < κ := by positivity
  have hκZ : (Constants.ℏ : ℝ) ^ 2 * κ = m * Z := by rw [hκdef]; field_simp
  have hee : -((Constants.ℏ : ℝ) ^ 2 * κ ^ 2 / (2 * m))
      = -(Z ^ 2 * m / (2 * (Constants.ℏ : ℝ) ^ 2)) := by
    rw [hκdef]; field_simp
  have hess := molecularHamiltonian_isEssentiallySelfAdjoint 1 m hm {(R, Z)}
  refine ⟨(memLp_expWave (d := 3 * 1) rfl hκ (oneCentre R)).toLp _, fun h0 => ?_, ?_⟩
  · have h1 : ∀ᵐ x : Space (3 * 1), False := by
      filter_upwards [MemLp.coeFn_toLp (memLp_expWave (d := 3 * 1) rfl hκ (oneCentre R)),
        (Lp.eq_zero_iff_ae_eq_zero).1 h0] with x h1 h2
      have h3 : (expWave κ (oneCentre R) x : ℂ) = 0 := h1.symm.trans h2
      exact (expWave_pos κ (oneCentre R) x).ne' (Complex.ofReal_eq_zero.1 h3)
    exact (NeZero.ne (volume : Measure (Space (3 * 1))))
      (ae_eq_bot.1 (eventually_false_iff_eq_bot.1 h1))
  · refine closure_apply_of_weak hess hess.isClosable ?_
    rintro ⟨φ, hφ⟩
    obtain ⟨f, rfl⟩ : φ ∈ SchwartzSubmodule (3 * 1) := by
      rw [← molecularHamiltonian_domain 1 m hm {(R, Z)}]; exact hφ
    have h := inner_expWave_hamiltonian (d := 3 * 1) rfl (molecularSystem 1 m hm {(R, Z)})
      (oneCentre R) (potential_one R Z) hκ hκZ f hφ
    rw [← hee]
    exact h

/-- If every spin component of a state is an eigenvector of the closed spinless Hamiltonian at `e`,
the state has energy `e`. -/
private lemma energy_eq_of_components {N : ℕ} {m : ℝ} {hm : 0 < m} (Ψ : ElectronState N m hm)
    {nuclei : Finset (Space 3 × ℝ)} {e : ℝ}
    (h : ∀ s, (Ψ.wave s, (e : ℂ) • Ψ.wave s)
      ∈ (molecularSystem N m hm nuclei).hamiltonianOperator.closure.graph) :
    Ψ.energy nuclei = e := by
  have h1 : antisymmetricHamiltonianClosed N m hm nuclei ⟨Ψ.1, Ψ.mem_domain nuclei⟩
      = (e : ℂ) • (Ψ.1 : antisymmetricSubspace N) := by
    refine Subtype.ext (PiLp.ext fun s => ?_)
    refine (antisymmetricHamiltonianClosed_apply_component Ψ nuclei s).trans ?_
    have h2 := h s
    rw [molecularHamiltonian_closure_eq] at h2
    obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff _).1 h2
    refine Eq.trans ?_ hy2
    have hy : y = ⟨Ψ.wave s, Ψ.wave_mem s, mem_potential_domain m hm nuclei ∅ (Ψ.wave_mem s)⟩ :=
      Subtype.ext hy1
    rw [hy]
    rfl
  have h3 : ‖(Ψ.1 : antisymmetricSubspace N)‖ = 1 := Ψ.2
  have h4 : inner ℂ (Ψ.1 : antisymmetricSubspace N) ((e : ℂ) • (Ψ.1 : antisymmetricSubspace N))
      = (e : ℂ) := by
    have h5 : inner ℂ (Ψ.1 : antisymmetricSubspace N) (Ψ.1 : antisymmetricSubspace N)
        = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, h3]; simp
    exact (inner_smul_right (𝕜 := ℂ) (Ψ.1 : antisymmetricSubspace N)
      (Ψ.1 : antisymmetricSubspace N) (e : ℂ)).trans (by rw [h5, mul_one])
  rw [ElectronState.energy, h1]
  exact (congrArg Complex.re h4).trans (Complex.ofReal_re e)

/-- One electron near one nucleus of positive charge has a state of energy `-m Z² / (2 ℏ²)`. -/
private lemma exists_energy_eq_one_electron (m : ℝ) (hm : 0 < m) (R : Space 3) {Z : ℝ}
    (hZ : 0 < Z) : ∃ Ψ : ElectronState 1 m hm,
      Ψ.energy {(R, Z)} = -(Z ^ 2 * m / (2 * (Constants.ℏ : ℝ) ^ 2)) := by
  obtain ⟨ψ, hψ0, hψ⟩ := exists_eigenvector_one_electron m hm R hZ
  set e : ℝ := -(Z ^ 2 * m / (2 * (Constants.ℏ : ℝ) ^ 2))
  set Φ : ElectronSpace 1 := WithLp.toLp 2 fun _ => ψ with hΦ
  have hΦ0 : Φ ≠ 0 := fun h => hψ0 (congrArg (fun Θ : ElectronSpace 1 => Θ fun _ => 0) h)
  have hanti : Φ ∈ antisymmetricSubspace 1 := by
    refine (mem_antisymmetricSubspace_iff Φ).2 fun σ s => ?_
    rw [Subsingleton.elim σ 1, lpComp_electronPerm_one]
    simp [hΦ]
  set r : ℂ := ((‖Φ‖⁻¹ : ℝ) : ℂ) with hr
  have hcomp : ∀ s, ((r • Φ : ElectronSpace 1) s, (e : ℂ) • (r • Φ : ElectronSpace 1) s)
      ∈ (molecularSystem 1 m hm {(R, Z)}).hamiltonianOperator.closure.graph := by
    intro s
    have h := Submodule.smul_mem _ r hψ
    have e1 : r • (ψ, (e : ℂ) • ψ) = (r • ψ, (e : ℂ) • (r • ψ)) :=
      Prod.ext rfl (smul_comm _ _ _)
    rw [e1] at h
    exact h
  have hdom : (⟨r • Φ, Submodule.smul_mem _ r hanti⟩ : antisymmetricSubspace 1)
      ∈ (antisymmetricHamiltonianClosed 1 m hm ∅).domain := by
    refine (mem_spinHamiltonian_closure_domain_iff 1 m hm ∅ _).2 fun s => ?_
    have h := LinearPMap.mem_domain_of_mem_graph (hcomp s)
    rw [molecularHamiltonian_closure_domain] at h
    exact h
  have hnorm : ‖(⟨r • Φ, Submodule.smul_mem _ r hanti⟩ : antisymmetricSubspace 1)‖ = 1 := by
    show ‖r • Φ‖ = 1
    rw [norm_smul, hr, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hΦ0)]
  exact ⟨⟨⟨_, hdom⟩, hnorm⟩, energy_eq_of_components _ hcomp⟩

/-- **The energy of a hydrogen-like atom.** One electron and one nucleus of charge `Z > 0` at any
point have ground-state energy `-m Z² / (2 ℏ²)`, in the units of this library, where the Coulomb
couplings are one. -/
theorem groundStateEnergy_one_electron (m : ℝ) (hm : 0 < m) (R : Space 3) {Z : ℝ} (hZ : 0 < Z) :
    groundStateEnergy 1 m hm {(R, Z)} = -(Z ^ 2 * m / (2 * (Constants.ℏ : ℝ) ^ 2)) := by
  obtain ⟨Ψ, hΨ⟩ := exists_energy_eq_one_electron m hm R hZ
  refine le_antisymm (hΨ ▸ Ψ.groundStateEnergy_le_energy _) ?_
  simpa using atom_groundStateEnergy_ge 1 m hm R hZ.le

/-- **Hydrogen-like atoms have a ground state.** For one electron, one nucleus of charge `Z > 0` at
any point, and any constant, a ground state exists. The proof uses the normalised function
`e^{-κ |x - R|}` with `κ = m Z / ℏ²` in both spin components. -/
theorem exists_isCoulombGroundState_one_electron (m : ℝ) (hm : 0 < m) (R : Space 3) {Z : ℝ}
    (hZ : 0 < Z) (c : ℝ) : ∃ Ψ : ElectronState 1 m hm, Ψ.IsCoulombGroundState c {(R, Z)} := by
  obtain ⟨Ψ, hΨ⟩ := exists_energy_eq_one_electron m hm R hZ
  exact ⟨Ψ, ElectronState.isCoulombGroundState_iff_energy.2
    (hΨ.trans (groundStateEnergy_one_electron m hm R hZ).symm)⟩

/-- **The density of a one-electron ground state fixes the nucleus.** Two ground states of
one electron, in the field of one nucleus each, the first of positive charge `Z`, have the same
density only if position and charge of the two nuclei agree. The charge `Z'` is not assumed
positive. For `Z' > 0` both ground states exist, by `exists_isCoulombGroundState_one_electron`. -/
theorem nucleus_eq_of_one_electron_density {m : ℝ} {hm : 0 < m} {R R' : Space 3} {Z Z' : ℝ}
    (hZ : 0 < Z) {c c' : ℝ} {Ψ Φ : ElectronState 1 m hm}
    (hΨ : Ψ.IsCoulombGroundState c {(R, Z)}) (hΦ : Φ.IsCoulombGroundState c' {(R', Z')})
    (hd : Ψ.density =ᵐ[volume] Φ.density) : R = R' ∧ Z = Z' := by
  have h := chargeMeasure_eq_iff.1 (hohenberg_kohn_coulomb one_pos hΨ hΦ hd)
  rw [nuclearCharge, nuclearCharge, Finset.sum_singleton, Finset.sum_singleton,
    Finsupp.single_eq_single_iff] at h
  exact h.resolve_right fun h0 => hZ.ne' h0.1

end OneElectron

end SKEFTHawking.DFT
