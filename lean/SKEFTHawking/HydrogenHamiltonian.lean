/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE of
https://github.com/hyllios/lean_dft; a copy is at docs/third-party/lean_dft-Apache-2.0.txt.
Authors: Miguel A. L. Marques

This file is `QM/Schrodinger/Hydrogen.lean` of lean_dft (commit 3f73d0f5) and remains under
that licence. lean_dft ships no NOTICE file.
Changes from the original: this header, and the import of its Coulomb file names the module here.
Statements and proofs are unchanged.
-/
import SKEFTHawking.CoulombHardyBound

/-!
# Hydrogen-like atoms are self-adjoint

For a particle of mass `m` in `ℝ^d`, `d ≥ 3`, in the Coulomb potential `c / |x|` (any real `c`;
`c = -Z` for a nucleus of charge `Z` in units with `e²/4πε₀ = 1`), Physlib's
`hamiltonianOperator = T + V` on the Schwartz functions is essentially self-adjoint, its closure
has domain `H²`, and it is bounded below.

## Main results

* `coulomb_relBound`: the Kato–Rellich bound `‖V ψ‖ ≤ ½ ‖T ψ‖ + b ‖ψ‖` on the Schwartz functions.
* `coulombHamiltonian_isEssentiallySelfAdjoint`, `coulombHamiltonian_closure_domain`.
* `coulombHamiltonian_bddBelow`: `re ⟨ψ, H̄ ψ⟩ ≥ -(c² K / 4) ‖ψ‖²` on the domain of the closure.
-/

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem

namespace QM.Schrodinger

open MeasureTheory SchwartzMap SpaceDHilbertSpace LinearPMap Complex Constants Filter Topology

variable {d : ℕ} (Q : SpaceDQuantumSystem d) {c : ℝ} (hQ : Q.potential = coulomb c) (hd : 3 ≤ d)

include hQ hd

lemma _root_.QuantumMechanics.SpaceDQuantumSystem.kineticOperator_domain_le_potentialOperator_domain :
    (kineticOperator (Q := Q)).domain ≤ Q.potentialOperator.domain := by
  intro x hx
  rw [kineticOperator_domain] at hx
  obtain ⟨f, rfl⟩ := hx
  rw [potentialOperator_eq, mem_mulOperator_domain_iff, hQ]
  exact memHS_coulomb_smul hd c f

lemma _root_.QuantumMechanics.SpaceDQuantumSystem.potentialOperator_schwartz (f : 𝓢(Space d, ℂ)) (h) :
    Q.potentialOperator ⟨schwartzIncl volume f, h⟩ =
      SpaceDHilbertSpace.mk (memHS_coulomb_smul hd c f) := by
  rw [SpaceDHilbertSpace.ext_iff]
  filter_upwards [mulOperator_apply_ae (μ := volume) (f := Complex.ofReal ∘ Q.potential)
    ⟨schwartzIncl volume f, h⟩, coeFn_mk (memHS_coulomb_smul hd c f)] with x h1 h2
  rw [h2]
  exact h1.trans (by rw [hQ])

/-- **The Kato–Rellich bound for the Coulomb potential.** -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.coulomb_relBound (x : (kineticOperator (Q := Q)).domain) :
    ‖Q.potentialOperator ⟨x, Q.kineticOperator_domain_le_potentialOperator_domain hQ hd x.2⟩‖ ≤
      1 / 2 * ‖kineticOperator (Q := Q) x‖ +
        c ^ 2 * Q.coulombConst / (4 * (1 / 2)) * ‖(x : Q.HS)‖ := by
  have hx : (x : Q.HS) ∈ SchwartzSubmodule d := by
    rw [← kineticOperator_domain (Q := Q)]; exact x.2
  obtain ⟨f, hf⟩ := hx
  have ex : x = ⟨schwartzIncl volume f, Q.schwartzIncl_mem_kineticOperator_domain f⟩ := by
    ext1; exact hf.symm
  subst ex
  rw [Q.potentialOperator_schwartz hQ hd f]
  exact Q.norm_coulomb_le hd c (by norm_num) f

omit hd in
lemma _root_.QuantumMechanics.SpaceDQuantumSystem.potentialOperator_isSymmetric_coulomb : Q.potentialOperator.IsSymmetric :=
  LinearPMap.IsSelfAdjoint.isSymmetric (Q.potentialOperator_isSelfAdjoint
    (by rw [hQ]; exact (measurable_coulomb c).aestronglyMeasurable))

lemma _root_.QuantumMechanics.SpaceDQuantumSystem.coulombHamiltonian_kato :
    Q.hamiltonianOperator.IsEssentiallySelfAdjoint ∧
      Q.hamiltonianOperator.closure.domain = (kineticOperator (Q := Q)).closure.domain := by
  rw [hamiltonianOperator_eq]
  have hc : 0 ≤ c ^ 2 * Q.coulombConst / (4 * (1 / 2)) :=
    div_nonneg (mul_nonneg (sq_nonneg c) Q.coulombConst_nonneg) (by norm_num)
  exact isEssentiallySelfAdjoint_add_of_relBound
    (Q.kineticOperator_domain_le_potentialOperator_domain hQ hd) (Q.coulomb_relBound hQ hd)
    Q.kineticOperator_isEssentiallySelfAdjoint (Q.potentialOperator_isSymmetric_coulomb hQ)
    (by norm_num) (by norm_num) hc

/-- **Hydrogen-like atoms**: `-ℏ²Δ/2m + c/|x|` on the Schwartz functions is essentially
self-adjoint. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.coulombHamiltonian_isEssentiallySelfAdjoint :
    Q.hamiltonianOperator.IsEssentiallySelfAdjoint :=
  (Q.coulombHamiltonian_kato hQ hd).1

/-- The closure of the Coulomb Hamiltonian has domain `H²`. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.coulombHamiltonian_closure_domain :
    Q.hamiltonianOperator.closure.domain = SobolevSubmodule d 2 := by
  rw [(Q.coulombHamiltonian_kato hQ hd).2, kineticOperator_closure_domain]

omit hQ hd in
/-- `re ⟨f, T f⟩ = ℏ²/2m Σ_i ‖∂_i f‖²`. -/
lemma _root_.QuantumMechanics.SpaceDQuantumSystem.re_inner_kineticOperator (f : 𝓢(Space d, ℂ)) :
    (inner ℂ (schwartzIncl volume f)
      (kineticOperator (Q := Q) ⟨_, Q.schwartzIncl_mem_kineticOperator_domain f⟩)).re =
      (ℏ : ℝ) ^ 2 / (2 * Q.m) *
        ∑ i, ‖schwartzIncl volume (LineDeriv.lineDerivOp (Space.basis (d := d) i) f)‖ ^ 2 := by
  rw [Q.inner_kineticOperator_eq_sum, Complex.ofReal_re]
  simp_rw [norm_schwartzIncl_momentumCLM, mul_pow, ← Finset.mul_sum]
  ring

/-- The lower bound on the Schwartz functions. -/
lemma _root_.QuantumMechanics.SpaceDQuantumSystem.coulombHamiltonian_bddBelow_schwartz (x : Q.hamiltonianOperator.domain) :
    -(c ^ 2 * Q.coulombConst / 4) * ‖(x : Q.HS)‖ ^ 2 ≤
      (inner ℂ (x : Q.HS) (Q.hamiltonianOperator x)).re := by
  have hx : (x : Q.HS) ∈ SchwartzSubmodule d := by
    rw [← kineticOperator_domain (Q := Q)]; exact x.2.1
  obtain ⟨f, hf⟩ := hx
  have hx2 : schwartzIncl volume f ∈ Q.hamiltonianOperator.domain := hf ▸ x.2
  have ex : x = ⟨schwartzIncl volume f, hx2⟩ := by ext1; exact hf.symm
  rw [ex]
  clear ex
  have hH : Q.hamiltonianOperator ⟨_, hx2⟩ =
      kineticOperator (Q := Q) ⟨_, Q.schwartzIncl_mem_kineticOperator_domain f⟩ +
        Q.potentialOperator ⟨_, hx2.2⟩ := rfl
  rw [hH, inner_add_right, Complex.add_re, Q.re_inner_kineticOperator f,
    Q.potentialOperator_schwartz hQ hd f]
  set S := ∑ i, ‖schwartzIncl volume (LineDeriv.lineDerivOp (Space.basis (d := d) i) f)‖ ^ 2
  set u := ‖schwartzIncl volume f‖
  set s := ‖SpaceDHilbertSpace.mk (memHS_coulomb_smul hd c f)‖
  have hs : s ^ 2 ≤ c ^ 2 * (2 / ((d : ℝ) - 2)) ^ 2 * S := by
    rw [norm_coulomb_sq_eq hd, mul_assoc]
    exact mul_le_mul_of_nonneg_left (integral_norm_sq_div_norm_sq_le hd f) (sq_nonneg c)
  have hcs : -(u * s) ≤ (inner ℂ (schwartzIncl volume f)
      (SpaceDHilbertSpace.mk (memHS_coulomb_smul hd c f))).re := by
    have := abs_re_le_norm (inner ℂ (schwartzIncl volume f)
      (SpaceDHilbertSpace.mk (memHS_coulomb_smul hd c f)))
    have := norm_inner_le_norm (𝕜 := ℂ) (schwartzIncl volume f)
      (SpaceDHilbertSpace.mk (memHS_coulomb_smul hd c f))
    have := neg_abs_le (inner ℂ (schwartzIncl volume f)
      (SpaceDHilbertSpace.mk (memHS_coulomb_smul hd c f))).re
    linarith
  -- `t - u s ≥ -k u²/4` with `t = ℏ²/2m S` and `s² ≤ k t`.
  have hm := Q.m_pos
  have hℏ : 0 < (ℏ : ℝ) := ℏ_pos
  set t := (ℏ : ℝ) ^ 2 / (2 * Q.m) * S
  set k := c ^ 2 * Q.coulombConst
  have hkt : s ^ 2 ≤ k * t := by
    have e : k * t = c ^ 2 * (2 / ((d : ℝ) - 2)) ^ 2 * S := by
      simp only [k, t, coulombConst]; field_simp
    rw [e]; exact hs
  have hk : 0 ≤ k := mul_nonneg (sq_nonneg c) Q.coulombConst_nonneg
  have ht : 0 ≤ t := by positivity
  have hs0 : 0 ≤ s := norm_nonneg _
  have hu0 : 0 ≤ u := norm_nonneg _
  have key : -(k / 4) * u ^ 2 ≤ t - u * s := by
    rcases hk.eq_or_lt with hk0 | hkpos
    · rw [← hk0] at hkt ⊢
      have : s = 0 := by nlinarith
      rw [this]; nlinarith
    · have h1 : k * (t - u * s + k / 4 * u ^ 2) ≥ (s - k * u / 2) ^ 2 := by nlinarith
      have h2 : 0 ≤ k * (t - u * s + k / 4 * u ^ 2) := le_trans (sq_nonneg _) h1
      have h3 : 0 ≤ t - u * s + k / 4 * u ^ 2 := nonneg_of_mul_nonneg_right h2 hkpos
      linarith
  linarith

/-- **Hydrogen-like atoms are bounded below**: `re ⟨ψ, H̄ ψ⟩ ≥ -(c² K / 4) ‖ψ‖²` on the domain of
the closure, with `K = (2/(d-2))² · 2m/ℏ²`. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.coulombHamiltonian_bddBelow (ψ : Q.hamiltonianOperator.closure.domain) :
    -(c ^ 2 * Q.coulombConst / 4) * ‖(ψ : Q.HS)‖ ^ 2 ≤
      (inner ℂ (ψ : Q.HS) (Q.hamiltonianOperator.closure ψ)).re := by
  have hcl : Q.hamiltonianOperator.IsClosable :=
    (Q.coulombHamiltonian_isEssentiallySelfAdjoint hQ hd).isClosable
  obtain ⟨u, h1, h2⟩ := (mem_graph_closure_iff hcl).mp
    ((mem_graph_iff _).mpr ⟨ψ, rfl, rfl⟩ : ((ψ : Q.HS), Q.hamiltonianOperator.closure ψ) ∈ _)
  have hl : Tendsto (fun n => -(c ^ 2 * Q.coulombConst / 4) * ‖(u n : Q.HS)‖ ^ 2) atTop
      (𝓝 (-(c ^ 2 * Q.coulombConst / 4) * ‖(ψ : Q.HS)‖ ^ 2)) :=
    ((h1.norm).pow 2).const_mul _
  have hr : Tendsto (fun n => (inner ℂ (u n : Q.HS) (Q.hamiltonianOperator (u n))).re) atTop
      (𝓝 (inner ℂ (ψ : Q.HS) (Q.hamiltonianOperator.closure ψ)).re) :=
    (Complex.continuous_re.tendsto _).comp (h1.inner h2)
  exact le_of_tendsto_of_tendsto' hl hr fun n => Q.coulombHamiltonian_bddBelow_schwartz hQ hd (u n)

end QM.Schrodinger
