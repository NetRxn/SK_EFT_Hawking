import SKEFTHawking.MolecularGroundState
import SKEFTHawking.LevyLiebFunctional
import SKEFTHawking.ElectronDensity
import SKEFTHawking.ExternalPotentialEnergy

/-!
# The Levy–Lieb functional of N electrons

`LevyLiebFunctional` states the constrained search for an abstract structure `LevyLiebData`. Here
the structure is constructed for `N` spin-half electrons of mass `m`:

* the states are the antisymmetric spin-position wavefunctions of norm one in the domain of the
  self-adjoint operator `T + V_ee`, that is `antisymmetricHamiltonianClosed` with no nuclei
  (`ElectronState`);
* the density is the one-particle density summed over spin (`electronDensity`);
* the energy is `⟪Ψ, (T + V_ee) Ψ⟫` (`internalEnergy`).

## Inputs (proved elsewhere)

* `energyExpectations_bddBelow`: energies are bounded below. It rests on the Kato–Rellich lower
  bound in `KatoRellichLowerBound`, adapted from hyllios/lean_dft.
* `integral_mul_electronDensity` and `re_inner_potential_eq_add`: the nuclear attraction is
  `∫ n v`.

## Derived here

* `electronLevyLiebData`: the structure, with no hypothesis beyond `0 < m`. The state space is
  nonempty.
* `densityMeasure_eq_nsmul`: by antisymmetry every electron contributes equally once spin is summed,
  so, as measures, `n = N Σ_s ∫ |Ψ_s|²` over the other electrons' positions.
* `ElectronState.internalEnergy_eq`: the internal energy is the kinetic expectation plus
  `∫ |Ψ|² Σ_{i<j} 1/|x_i - x_j|`, summed over spin.
* `ElectronState.energy_eq`: `⟪Ψ, H Ψ⟫ = ⟪Ψ, (T + V_ee) Ψ⟫ + ∫ n v`, where `n v` is integrable
  (`ElectronState.integrable_density_mul_nuclearPotential`).
* `groundStateEnergy_eq_iInf_levyLieb`: `E₀ = inf_n (F_LL[n] + ∫ n v)`, over the densities `n` of
  these states, for every finite set of nuclei with real charges.

## Scope

* States are in the operator domain, whose spin components are `H²`
  (`mem_antisymmetricHamiltonian_closure_domain_iff_sobolev` in `MolecularSobolevDomain`). The usual
  functional searches over the form domain `H¹`; no comparison of the two is proved here. The infimum in
  `groundStateEnergy_eq_iInf_levyLieb` is over densities of `H²` states only.
* `F_LL n` searches the states whose `electronDensity` is exactly the function `n`, and is `0` by
  convention when there are none. A function equal to a density almost everywhere can therefore have
  `F_LL n = 0`. Statements quantify over the functions `electronDensity Ψ`, which are not
  characterised.
* No minimiser is shown to exist in this file, for the constrained search or for `E₀`.
  `CoulombHohenbergKohn` has one for `E₀` with one electron and one nucleus of positive charge
  (`exists_isCoulombGroundState_one_electron`, `groundStateEnergy_one_electron`). It also constructs
  the `GroundStateData` of these states and proves the Hohenberg–Kohn theorem for Coulomb potentials
  (`hohenberg_kohn_coulomb`).

## Prior work (libraries as of 2026-12-27)

lean_dft (hyllios, Apache-2.0, `DFT/Continuum/Coulomb/`) has these results for spinless antisymmetric
states: the split of the energy into internal energy and `∫ n v` and the ground energy as an infimum
over `H²` trials (`GroundDensity`), and the constrained search in `H¹` with minimisers and Lieb
duality. atlas-coelestis (sherrylixuecheng) has the `H¹` energy as an infimum of functional plus
pairing. This file adds spin and uses this library's Hamiltonian. It is not a port of either.

`docs/audits/2026-10-17-publication-substance-construction/D10_MANY_ELECTRON_CONSTRAINED_SEARCH.md`
has a written proof, not formalised, of the corresponding `H¹` statement. It identifies the total
densities exactly and shows that every constrained minimum is attained. It does not identify its
quadratic form with the operator used here.
-/

namespace SKEFTHawking.DFT
open MeasureTheory QuantumMechanics LinearPMap

section
variable (N : ℕ) (m : ℝ) (hm : 0 < m)

/-- Normalised antisymmetric states in the domain of the kinetic-plus-repulsion operator. -/
def ElectronState : Type :=
  {Ψ : (antisymmetricHamiltonianClosed N m hm ∅).domain // ‖(Ψ : antisymmetricSubspace N)‖ = 1}

variable {N m hm}

/-- The underlying spin-position wavefunction. -/
def ElectronState.wave (Ψ : ElectronState N m hm) : ElectronSpace N :=
  ((Ψ.1 : antisymmetricSubspace N) : ElectronSpace N)

/-- The one-particle density, summed over spin. -/
noncomputable def ElectronState.density (Ψ : ElectronState N m hm) : Space 3 → ℝ :=
  electronDensity Ψ.wave

/-- The kinetic plus electron-repulsion energy. -/
noncomputable def ElectronState.internalEnergy (Ψ : ElectronState N m hm) : ℝ :=
  (inner ℂ (Ψ.1 : antisymmetricSubspace N) (antisymmetricHamiltonianClosed N m hm ∅ Ψ.1)).re

/-- The density integrates to the number of electrons. -/
theorem ElectronState.integral_density (Ψ : ElectronState N m hm) : ∫ r, Ψ.density r = N := by
  have h : ‖Ψ.wave‖ = 1 := Ψ.2
  exact (integral_electronDensity Ψ.wave).trans (by rw [h]; ring)

/-- Each spin component is in the domain of the closed kinetic operator. -/
lemma ElectronState.wave_mem (Ψ : ElectronState N m hm) (s : Fin N → Fin 2) :
    Ψ.wave s ∈ (molecularSystem N m hm ∅).kineticOperator.closure.domain :=
  (mem_spinHamiltonian_closure_domain_iff N m hm ∅ Ψ.wave).1 Ψ.1.2 s

/-- The domain does not depend on the nuclei. -/
lemma ElectronState.mem_domain (Ψ : ElectronState N m hm) (nuclei : Finset (Space 3 × ℝ)) :
    (Ψ.1 : antisymmetricSubspace N) ∈ (antisymmetricHamiltonianClosed N m hm nuclei).domain :=
  (mem_spinHamiltonian_closure_domain_iff N m hm nuclei Ψ.wave).2 Ψ.wave_mem

variable (N m hm)

instance : Nonempty (ElectronState N m hm) := by
  obtain ⟨_, ⟨_, ⟨Ψ, h, rfl⟩, rfl⟩⟩ := energyExpectations_nonempty N m hm ∅
  exact ⟨⟨Ψ, h⟩⟩

/-- **The Levy–Lieb structure of `N` electrons.** -/
noncomputable def electronLevyLiebData : LevyLiebData (ElectronState N m hm) (Space 3) where
  TW := ElectronState.internalEnergy
  density := ElectronState.density
  fiber_bddBelow n := by
    obtain ⟨c, hc⟩ := energyExpectations_bddBelow N m hm ∅
    refine ⟨c, ?_⟩
    rintro _ ⟨Ψ, rfl⟩
    exact hc ⟨_, ⟨Ψ.1.1, Ψ.1.2, rfl⟩, rfl⟩

/-- Energy in the field of the nuclei. -/
noncomputable def ElectronState.energy {N m hm} (Ψ : ElectronState N m hm)
    (nuclei : Finset (Space 3 × ℝ)) : ℝ :=
  (inner ℂ (Ψ.1 : antisymmetricSubspace N)
    (antisymmetricHamiltonianClosed N m hm nuclei ⟨Ψ.1, Ψ.mem_domain nuclei⟩)).re

/-- The Hamiltonian acts on each spin component as the closed kinetic operator plus the
potential. -/
lemma antisymmetricHamiltonianClosed_apply_component {N m hm} (Ψ : ElectronState N m hm)
    (nuclei : Finset (Space 3 × ℝ)) (s : Fin N → Fin 2) :
    ((antisymmetricHamiltonianClosed N m hm nuclei ⟨Ψ.1, Ψ.mem_domain nuclei⟩ :
        antisymmetricSubspace N) : ElectronSpace N) s
      = (molecularSystem N m hm ∅).kineticOperator.closure ⟨Ψ.wave s, Ψ.wave_mem s⟩
        + (molecularSystem N m hm nuclei).potentialOperator
            ⟨Ψ.wave s, mem_potential_domain m hm nuclei ∅ (Ψ.wave_mem s)⟩ := by
  have hs : ∀ s, Ψ.wave s ∈ (molecularSystem N m hm nuclei).hamiltonianOperator.closure.domain := by
    intro s
    rw [molecularHamiltonian_closure_domain]
    exact Ψ.wave_mem s
  have h1 : (spinHamiltonian N m hm nuclei).closure ⟨Ψ.wave, Ψ.mem_domain nuclei⟩
      = copies (Fin N → Fin 2) (molecularSystem N m hm nuclei).hamiltonianOperator.closure
          ⟨Ψ.wave, hs⟩ :=
    applyEq_of_pmap_eq (spinHamiltonian_closure N m hm nuclei) _ _
  have h2 := congrArg (fun Φ : ElectronSpace N => Φ s) h1
  refine Eq.trans h2 ?_
  exact applyEq_of_pmap_eq (molecularHamiltonian_closure_eq N m hm nuclei) _ (hs s)

/-- The energy is the sum over spin of a kinetic and a potential expectation. -/
lemma ElectronState.energy_eq_sum {N m hm} (Ψ : ElectronState N m hm)
    (nuclei : Finset (Space 3 × ℝ)) :
    Ψ.energy nuclei = ∑ s,
      ((inner ℂ (Ψ.wave s) ((molecularSystem N m hm ∅).kineticOperator.closure
          ⟨Ψ.wave s, Ψ.wave_mem s⟩)).re
        + (inner ℂ (Ψ.wave s) ((molecularSystem N m hm nuclei).potentialOperator
            ⟨Ψ.wave s, mem_potential_domain m hm nuclei ∅ (Ψ.wave_mem s)⟩)).re) := by
  have h : (inner ℂ (Ψ.1 : antisymmetricSubspace N)
      (antisymmetricHamiltonianClosed N m hm nuclei ⟨Ψ.1, Ψ.mem_domain nuclei⟩) : ℂ)
      = ∑ s, inner ℂ (Ψ.wave s)
        (((antisymmetricHamiltonianClosed N m hm nuclei ⟨Ψ.1, Ψ.mem_domain nuclei⟩ :
          antisymmetricSubspace N) : ElectronSpace N) s) :=
    PiLp.inner_apply (𝕜 := ℂ) Ψ.wave _
  refine (congrArg Complex.re h).trans ((Complex.re_sum _ _).trans ?_)
  refine Finset.sum_congr rfl fun s _ => ?_
  exact (congrArg (fun z => (inner ℂ (Ψ.wave s) z : ℂ).re)
    (antisymmetricHamiltonianClosed_apply_component Ψ nuclei s)).trans
    ((congrArg Complex.re (inner_add_right _ _ _)).trans (Complex.add_re _ _))

/-- The internal energy is the kinetic expectation plus the electron repulsion. The repulsion
integrals converge, by `integrable_norm_sq_mul`. -/
theorem ElectronState.internalEnergy_eq {N m hm} (Ψ : ElectronState N m hm) :
    Ψ.internalEnergy = ∑ s,
      ((inner ℂ (Ψ.wave s) ((molecularSystem N m hm ∅).kineticOperator.closure
          ⟨Ψ.wave s, Ψ.wave_mem s⟩)).re
        + ∫ x, ‖Ψ.wave s x‖ ^ 2 * molecularCoulombPotential ∅ x) :=
  (Ψ.energy_eq_sum ∅).trans <| Finset.sum_congr rfl fun s _ => congrArg _ <|
    re_inner_mulOperator (molecularCoulombPotential ∅)
      ⟨Ψ.wave s, mem_potential_domain m hm ∅ ∅ (Ψ.wave_mem s)⟩

/-- The nuclei enter the energy only through the density. The integral is a genuine one, by
`ElectronState.integrable_density_mul_nuclearPotential`. -/
theorem ElectronState.energy_eq {N m hm} (Ψ : ElectronState N m hm)
    (nuclei : Finset (Space 3 × ℝ)) :
    Ψ.energy nuclei
      = Ψ.internalEnergy + ∫ r, Ψ.density r * nuclearPotential nuclei r := by
  have h0 : Ψ.internalEnergy = Ψ.energy ∅ := rfl
  have hden := integral_mul_electronDensity Ψ.wave (measurable_nuclearPotential nuclei)
    fun s i => integrable_nuclearPotential m hm nuclei (Ψ.wave_mem s) i
  refine Eq.trans ?_ (congrArg (Ψ.internalEnergy + ·) hden.symm)
  rw [h0, Ψ.energy_eq_sum nuclei, Ψ.energy_eq_sum ∅, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [add_assoc]
  exact congrArg _ (re_inner_potential_eq_add m hm nuclei (Ψ.wave_mem s))

/-- Every electron has the same position distribution once spin is summed. It can fail for a
single spin label. -/
theorem sum_electronMeasure_eq {N : ℕ} {Ψ : ElectronSpace N} (hΨ : Ψ ∈ antisymmetricSubspace N)
    (i j : Fin N) : ∑ s, electronMeasure Ψ s i = ∑ s, electronMeasure Ψ s j := by
  let τ := Equiv.swap i j
  rw [← Equiv.sum_comp (Equiv.arrowCongr τ.symm (Equiv.refl (Fin 2)))
    (fun s : Fin N → Fin 2 => electronMeasure Ψ s j)]
  refine Finset.sum_congr rfl fun s _ => ?_
  change electronMeasure Ψ s i = electronMeasure Ψ (s ∘ τ) j
  have hmp := (electronPerm τ).measurePreserving
  have hae : (fun x => ‖Ψ s x‖ₑ ^ 2) =ᵐ[volume]
      fun x => ‖Ψ (s ∘ τ) (electronPerm τ x)‖ₑ ^ 2 := by
    have h := (mem_antisymmetricSubspace_iff Ψ).1 hΨ τ s
    have h1 := lpComp_ae (electronPerm τ) (Ψ (s ∘ τ))
    rw [h] at h1
    filter_upwards [h1, Lp.coeFn_smul (((Equiv.Perm.sign τ : ℤ) : ℂ)) (Ψ s)] with x h2 h3
    rw [h3] at h2
    rw [← Function.comp_apply (f := (Ψ (s ∘ τ))), ← h2]
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  ext A hA
  have hm1 := measurable_electronPos (N := N) i
  have hm2 := measurable_electronPos (N := N) j
  rw [electronMeasure, electronMeasure, Measure.map_apply hm1 hA, Measure.map_apply hm2 hA,
    withDensity_apply _ (hm1 hA), withDensity_apply _ (hm2 hA),
    setLIntegral_congr_fun_ae (hm1 hA) (hae.mono fun x hx _ => hx)]
  have := hmp.setLIntegral_comp_preimage_emb (electronPerm τ).toHomeomorph.measurableEmbedding
    (fun x => ‖Ψ (s ∘ τ) x‖ₑ ^ 2) ((fun x => electronPos x j) ⁻¹' A)
  rw [← this]
  congr 2
  ext x
  simp [electronPos_electronPerm, τ]

/-- The density is `N` times the position distribution of any one electron. -/
theorem densityMeasure_eq_nsmul {N : ℕ} {Ψ : ElectronSpace N} (hΨ : Ψ ∈ antisymmetricSubspace N)
    (j : Fin N) : densityMeasure Ψ = N • ∑ s, electronMeasure Ψ s j := by
  rw [densityMeasure, Finset.sum_comm,
    Finset.sum_congr rfl fun i _ => sum_electronMeasure_eq hΨ i j]
  simp

/-- The nuclear potential is integrable against the density. -/
theorem ElectronState.integrable_density_mul_nuclearPotential {N m hm} (Ψ : ElectronState N m hm)
    (nuclei : Finset (Space 3 × ℝ)) :
    Integrable fun r => Ψ.density r * nuclearPotential nuclei r :=
  integrable_mul_electronDensity Ψ.wave (measurable_nuclearPotential nuclei)
    fun s i => integrable_nuclearPotential m hm nuclei (Ψ.wave_mem s) i

/-- **Levy–Lieb variational principle.** The ground-state energy in the field of the nuclei is
the infimum of `F_LL[n] + ∫ n v` over the densities of antisymmetric states in the operator
domain. -/
theorem groundStateEnergy_eq_iInf_levyLieb (nuclei : Finset (Space 3 × ℝ)) :
    groundStateEnergy N m hm nuclei
      = ⨅ n : Set.range (ElectronState.density (N := N) (m := m) (hm := hm)),
          ((electronLevyLiebData N m hm).F_LL n + ∫ r, n.1 r * nuclearPotential nuclei r) := by
  have hE : ∀ Ψ : ElectronState N m hm, groundStateEnergy N m hm nuclei
      ≤ Ψ.internalEnergy + ∫ r, Ψ.density r * nuclearPotential nuclei r := fun Ψ =>
    (groundStateEnergy_le N m hm nuclei ⟨Ψ.1, Ψ.mem_domain nuclei⟩ Ψ.2).trans_eq
      (Ψ.energy_eq nuclei)
  have hlow : ∀ n : Set.range (ElectronState.density (N := N) (m := m) (hm := hm)),
      groundStateEnergy N m hm nuclei
        ≤ (electronLevyLiebData N m hm).F_LL n + ∫ r, n.1 r * nuclearPotential nuclei r := by
    rintro ⟨_, Ψ₀, rfl⟩
    rw [← sub_le_iff_le_add]
    have : Nonempty {Ψ // (electronLevyLiebData N m hm).density Ψ = Ψ₀.density} := ⟨⟨Ψ₀, rfl⟩⟩
    refine le_ciInf fun Φ => ?_
    have h := hE Φ.1
    have hd : Φ.1.density = Ψ₀.density := Φ.2
    rw [hd] at h
    exact sub_le_iff_le_add.mpr h
  have : Nonempty (Set.range (ElectronState.density (N := N) (m := m) (hm := hm))) :=
    (Set.range_nonempty _).to_subtype
  refine le_antisymm (le_ciInf hlow) (le_csInf (energyExpectations_nonempty N m hm nuclei) ?_)
  rintro _ ⟨_, ⟨Φ, hΦ, rfl⟩, rfl⟩
  have hmem : (Φ : antisymmetricSubspace N) ∈ (antisymmetricHamiltonianClosed N m hm ∅).domain :=
    (mem_spinHamiltonian_closure_domain_iff N m hm ∅ _).2
      ((mem_spinHamiltonian_closure_domain_iff N m hm nuclei _).1 Φ.2)
  let Ψ : ElectronState N m hm := ⟨⟨Φ, hmem⟩, hΦ⟩
  refine (ciInf_le ⟨_, Set.forall_mem_range.2 hlow⟩ ⟨Ψ.density, Ψ, rfl⟩).trans ?_
  refine le_trans (add_le_add_left (levyLieb_functional (electronLevyLiebData N m hm) _ Ψ rfl) _) ?_
  exact (Ψ.energy_eq nuclei).ge

end
end SKEFTHawking.DFT
