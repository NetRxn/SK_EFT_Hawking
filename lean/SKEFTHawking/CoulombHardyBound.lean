/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE of
https://github.com/hyllios/lean_dft; a copy is at docs/third-party/lean_dft-Apache-2.0.txt.
Authors: Miguel A. L. Marques

This file is `QM/Schrodinger/Coulomb.lean` of lean_dft (commit 3f73d0f5) and remains under
that licence. lean_dft ships no NOTICE file.
Changes from the original: this header, and the imports of its Hardy, kinetic and Kato–Rellich files name the modules here.
Statements and proofs are unchanged.
-/
import SKEFTHawking.HardyInequality
import SKEFTHawking.KineticSobolevDomain
import SKEFTHawking.KatoRellichCore

/-!
# The Coulomb potential is infinitesimally small with respect to the kinetic energy

On `Space d` with `d ≥ 3`, Hardy's inequality and `Σ_i ‖∂_i f‖² = (2m/ℏ²) ⟨f, T f⟩ ≤
(2m/ℏ²) ‖f‖ ‖T f‖` give, for Schwartz `f`,
`‖f / |x|‖² ≤ K ‖f‖ ‖T f‖` with `K = (2/(d-2))² · 2m/ℏ²`,
hence `‖(c/|x|) f‖ ≤ a ‖T f‖ + c² K / (4a) ‖f‖` for every `a > 0`.

## Main results

* `QM.Schrodinger.integral_norm_sq_div_norm_sq_le`: Hardy's inequality on `Space d`.
* `SpaceDQuantumSystem.sum_norm_deriv_sq_le`: `Σ_i ‖∂_i f‖² ≤ (2m/ℏ²) ‖f‖ ‖T f‖`.
* `SpaceDQuantumSystem.integral_coulomb_sq_le`: `∫ |f|²/|x|² ≤ K ‖f‖ ‖T f‖`.
* `SpaceDQuantumSystem.norm_coulomb_le`: `‖(c/|x|) f‖ ≤ a ‖T f‖ + c² K/(4a) ‖f‖` for every `a > 0`.
-/

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem

namespace QM.Schrodinger

open MeasureTheory SchwartzMap SpaceDHilbertSpace LinearPMap Complex Constants

variable {d : ℕ} (Q : SpaceDQuantumSystem d)

/-- `‖f‖² = ∫ ‖f x‖²` for the `L²` class of a Schwartz function. -/
lemma norm_schwartzIncl_sq (f : 𝓢(Space d, ℂ)) :
    ‖schwartzIncl volume f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have h := SchwartzSubmodule.schwartzEquiv_inner (μ := volume) f f
  rw [Submodule.coe_inner, SchwartzSubmodule.schwartzEquiv_apply_coe,
    inner_self_eq_norm_sq_to_K] at h
  have h2 : ∀ x, (starRingEnd ℂ) (f x) * f x = ((‖f x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [funext h2, integral_complex_ofReal] at h
  have h' : ((‖schwartzIncl volume f‖ ^ 2 : ℝ) : ℂ) = ((∫ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; exact h
  exact Complex.ofReal_injective h'

lemma fderiv_basis_eq_lineDerivOp (f : 𝓢(Space d, ℂ)) (i : Fin d) (x : Space d) :
    fderiv ℝ f x (Space.basis i) = LineDeriv.lineDerivOp (Space.basis i) f x := by
  rw [lineDerivOp_apply, f.differentiableAt.lineDeriv_eq_fderiv]

/-- **Hardy's inequality** on `Space d`, `d ≥ 3`. -/
theorem integral_norm_sq_div_norm_sq_le (hd : 3 ≤ d) (f : 𝓢(Space d, ℂ)) :
    ∫ x, ‖f x‖ ^ 2 / ‖x‖ ^ 2 ≤ (2 / ((d : ℝ) - 2)) ^ 2 *
      ∑ i, ‖schwartzIncl volume (LineDeriv.lineDerivOp (Space.basis (d := d) i) f)‖ ^ 2 := by
  have h := SchwartzMap.hardy_inequality_of_orthonormalBasis Space.basis hd f
  simp_rw [fderiv_basis_eq_lineDerivOp] at h
  rw [integral_finsetSum _ fun i _ => SchwartzMap.integrable_norm_sq _] at h
  simp_rw [norm_schwartzIncl_sq]
  exact h

lemma _root_.QuantumMechanics.SpaceDQuantumSystem.schwartzIncl_mem_kineticOperator_domain (f : 𝓢(Space d, ℂ)) :
    schwartzIncl volume f ∈ (kineticOperator (Q := Q)).domain := by
  rw [kineticOperator_domain]; exact ⟨f, rfl⟩

/-- `Σ_i ‖∂_i f‖² ≤ (2m/ℏ²) ‖f‖ ‖T f‖`. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.sum_norm_deriv_sq_le (f : 𝓢(Space d, ℂ)) :
    ∑ i, ‖schwartzIncl volume (LineDeriv.lineDerivOp (Space.basis (d := d) i) f)‖ ^ 2 ≤
      2 * Q.m / (ℏ : ℝ) ^ 2 * (‖schwartzIncl volume f‖ *
        ‖kineticOperator (Q := Q) ⟨_, Q.schwartzIncl_mem_kineticOperator_domain f⟩‖) := by
  have hf := Q.schwartzIncl_mem_kineticOperator_domain f
  have h := congrArg Complex.re (Q.inner_kineticOperator_eq_sum f hf)
  rw [Complex.ofReal_re] at h
  have hcs := re_inner_le_norm (𝕜 := ℂ) (schwartzIncl volume f) (kineticOperator (Q := Q) ⟨_, hf⟩)
  rw [RCLike.re_to_complex, h] at hcs
  simp_rw [norm_schwartzIncl_momentumCLM, mul_pow, ← Finset.mul_sum] at hcs
  have hm := Q.m_pos
  have hℏ : 0 < (ℏ : ℝ) ^ 2 := by have := ℏ_pos; positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hℏ]
  set S := ∑ i, ‖schwartzIncl volume (LineDeriv.lineDerivOp (Space.basis (d := d) i) f)‖ ^ 2
  have : (2 * Q.m)⁻¹ * ((ℏ : ℝ) ^ 2 * S) * (2 * Q.m) = (ℏ : ℝ) ^ 2 * S := by
    field_simp
  nlinarith

/-- The constant `K = (2/(d-2))² · 2m/ℏ²`. -/
noncomputable def _root_.QuantumMechanics.SpaceDQuantumSystem.coulombConst : ℝ := (2 / ((d : ℝ) - 2)) ^ 2 * (2 * Q.m / (ℏ : ℝ) ^ 2)

lemma _root_.QuantumMechanics.SpaceDQuantumSystem.coulombConst_nonneg : 0 ≤ Q.coulombConst := by
  have := Q.m_pos; unfold coulombConst; positivity

/-- **The Coulomb bound**: `∫ |f|²/|x|² ≤ K ‖f‖ ‖T f‖` on `Space d`, `d ≥ 3`. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.integral_coulomb_sq_le (hd : 3 ≤ d) (f : 𝓢(Space d, ℂ)) :
    ∫ x, ‖f x‖ ^ 2 / ‖x‖ ^ 2 ≤ Q.coulombConst * (‖schwartzIncl volume f‖ *
      ‖kineticOperator (Q := Q) ⟨_, Q.schwartzIncl_mem_kineticOperator_domain f⟩‖) := by
  refine (integral_norm_sq_div_norm_sq_le hd f).trans ?_
  rw [coulombConst, mul_assoc]
  exact mul_le_mul_of_nonneg_left (Q.sum_norm_deriv_sq_le f) (sq_nonneg _)

/-! ### The Coulomb potential as a relatively bounded operator -/

/-- The Coulomb potential `c / ‖x‖` (with `c / 0 = 0`). -/
noncomputable def coulomb (c : ℝ) (x : Space d) : ℝ := c / ‖x‖

lemma norm_mk_sq {g : Space d → ℂ} (hg : MemHS g volume) :
    ‖SpaceDHilbertSpace.mk hg‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 := by
  have h := inner_mk_mk hg hg
  rw [inner_self_eq_norm_sq_to_K] at h
  have h2 : ∀ x, (starRingEnd ℂ) (g x) * g x = ((‖g x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [funext h2, integral_complex_ofReal] at h
  have h' : ((‖SpaceDHilbertSpace.mk hg‖ ^ 2 : ℝ) : ℂ) = ((∫ x, ‖g x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; exact h
  exact Complex.ofReal_injective h'

lemma measurable_coulomb (c : ℝ) : Measurable (coulomb (d := d) c) :=
  measurable_const.div measurable_norm

lemma norm_coulomb_smul_sq (c : ℝ) (f : 𝓢(Space d, ℂ)) (x : Space d) :
    ‖((Complex.ofReal ∘ coulomb (d := d) c) • ⇑(schwartzIncl volume f)) x‖ ^ 2 =
      c ^ 2 * (‖(schwartzIncl volume f) x‖ ^ 2 / ‖x‖ ^ 2) := by
  simp only [Pi.smul_apply', Function.comp_apply, coulomb, smul_eq_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_div, abs_norm, mul_pow, div_pow, sq_abs]
  ring

/-- The `L²` class of a Schwartz function is in the domain of the Coulomb potential (`d ≥ 3`). -/
lemma memHS_coulomb_smul (hd : 3 ≤ d) (c : ℝ) (f : 𝓢(Space d, ℂ)) :
    MemHS ((Complex.ofReal ∘ coulomb (d := d) c) • ⇑(schwartzIncl volume f)) volume := by
  rw [memHS_iff]
  refine ⟨((Complex.measurable_ofReal.comp (measurable_coulomb c)).aestronglyMeasurable).smul
    (Lp.aestronglyMeasurable _), ?_⟩
  have hi := (SchwartzMap.integrable_norm_sq_div_norm_sq_of_orthonormalBasis Space.basis hd
    f).const_mul (c ^ 2)
  refine hi.congr ?_
  filter_upwards [QM.Schrodinger.schwartzIncl_coe_ae f] with x hx
  rw [norm_coulomb_smul_sq, hx]

/-- `‖(c/|x|) f‖² = c² ∫ |f|²/|x|²`. -/
lemma norm_coulomb_sq_eq (hd : 3 ≤ d) (c : ℝ) (f : 𝓢(Space d, ℂ)) :
    ‖SpaceDHilbertSpace.mk (memHS_coulomb_smul hd c f)‖ ^ 2 = c ^ 2 * ∫ x, ‖f x‖ ^ 2 / ‖x‖ ^ 2 := by
  rw [norm_mk_sq, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [QM.Schrodinger.schwartzIncl_coe_ae f] with x hx
  rw [norm_coulomb_smul_sq, hx]

/-- `‖(c/|x|) f‖² ≤ c² K ‖f‖ ‖T f‖`. -/
lemma _root_.QuantumMechanics.SpaceDQuantumSystem.norm_coulomb_sq_le (hd : 3 ≤ d) (c : ℝ) (f : 𝓢(Space d, ℂ)) :
    ‖SpaceDHilbertSpace.mk (memHS_coulomb_smul hd c f)‖ ^ 2 ≤ c ^ 2 * Q.coulombConst *
      (‖schwartzIncl volume f‖ *
        ‖kineticOperator (Q := Q) ⟨_, Q.schwartzIncl_mem_kineticOperator_domain f⟩‖) := by
  rw [norm_coulomb_sq_eq hd, mul_assoc]
  exact mul_le_mul_of_nonneg_left (Q.integral_coulomb_sq_le hd f) (sq_nonneg c)

/-- **The Coulomb potential is infinitesimally small with respect to the kinetic energy**: for every
`a > 0`, `‖(c/|x|) f‖ ≤ a ‖T f‖ + c² K / (4a) ‖f‖`. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.norm_coulomb_le (hd : 3 ≤ d) (c : ℝ) {a : ℝ} (ha : 0 < a) (f : 𝓢(Space d, ℂ)) :
    ‖SpaceDHilbertSpace.mk (memHS_coulomb_smul hd c f)‖ ≤
      a * ‖kineticOperator (Q := Q) ⟨_, Q.schwartzIncl_mem_kineticOperator_domain f⟩‖ +
        c ^ 2 * Q.coulombConst / (4 * a) * ‖schwartzIncl volume f‖ := by
  set u := ‖schwartzIncl volume f‖
  set v := ‖kineticOperator (Q := Q) ⟨_, Q.schwartzIncl_mem_kineticOperator_domain f⟩‖
  set k := c ^ 2 * Q.coulombConst
  have hk : 0 ≤ k := mul_nonneg (sq_nonneg c) Q.coulombConst_nonneg
  have h := Q.norm_coulomb_sq_le hd c f
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (h.trans ?_)
  have e : (a * v + k / (4 * a) * u) ^ 2 - k * (u * v) = (a * v - k / (4 * a) * u) ^ 2 := by
    field_simp; ring
  nlinarith [sq_nonneg (a * v - k / (4 * a) * u)]

end QM.Schrodinger
