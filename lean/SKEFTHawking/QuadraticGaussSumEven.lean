import Mathlib

/-!
# Quadratic Gauss sum with even denominator

For every positive even `M`, `∑_{r < M} exp(π i r² / M) = exp(π i / 4) √M`.
The phase is obtained from the transformation law of the Jacobi theta function
at the cusp `1/M`.
-/

open Complex Filter Topology HurwitzZeta
open scoped Real

namespace SKEFTHawking.GaussSumEven

/-- Residue-class splitting of the theta series near the cusp `1/M`. -/
theorem jacobiTheta_near_cusp (M : ℕ) [NeZero M] (hM : Even M) {ε : ℝ} (hε : 0 < ε) :
    jacobiTheta (1 / (M : ℂ) + I * ε) =
      ∑ r : Fin M, cexp (π * I * (r : ℂ) ^ 2 / M) *
        (evenKernel ((r : ℝ) / M : ℝ) (ε * (M : ℝ) ^ 2) : ℂ) := by
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hM0' : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hMpos : (0 : ℝ) < M := by positivity
  have him : 0 < (1 / (M : ℂ) + I * ε).im := by
    have : (1 / (M : ℂ)).im = 0 := by
      rw [show (1 / (M : ℂ)) = ((1 / M : ℝ) : ℂ) by push_cast; ring]; exact ofReal_im _
    rw [add_im, this]; simpa using hε
  have h1 := hasSum_jacobiTheta₂_term 0 him
  rw [← jacobiTheta_eq_jacobiTheta₂] at h1
  have h2 := (Int.divModEquiv M).symm.hasSum_iff.mpr h1
  have h3 := ((Equiv.prodComm (Fin M) ℤ).hasSum_iff.mpr h2)
  have key : ∀ (r : Fin M) (n : ℤ),
      jacobiTheta₂_term (n * M + (r : ℕ)) 0 (1 / (M : ℂ) + I * ε) =
      cexp (π * I * (r : ℂ) ^ 2 / M) *
        (Real.exp (-π * (n + (r : ℝ) / M) ^ 2 * (ε * (M : ℝ) ^ 2)) : ℂ) := by
    intro r n
    obtain ⟨q, hq⟩ := hM
    rw [jacobiTheta₂_term, ofReal_exp, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨q * n ^ 2 + n * r, ?_⟩
    have hq' : (M : ℂ) = q + q := by exact_mod_cast hq
    have h4 : ((n : ℂ) * M + r) ^ 2 * (1 / (M : ℂ)) = M * n ^ 2 + 2 * n * r + r ^ 2 / M := by
      field_simp
      ring
    have h5 : ((n : ℂ) + r / M) ^ 2 * (ε * (M : ℂ) ^ 2) = ε * (n * M + r) ^ 2 := by
      field_simp
    push_cast
    linear_combination (π * I) * h4 + π * h5 + π * I * n ^ 2 * hq'
      + (π * ε * (n * M + r) ^ 2) * I_sq
  have h6 : ∀ r : Fin M, HasSum (fun n : ℤ =>
      jacobiTheta₂_term (n * M + (r : ℕ)) 0 (1 / (M : ℂ) + I * ε))
      (cexp (π * I * (r : ℂ) ^ 2 / M) *
        (evenKernel ((r : ℝ) / M : ℝ) (ε * (M : ℝ) ^ 2) : ℂ)) := by
    intro r
    simp_rw [key r]
    refine HasSum.mul_left _ ?_
    exact hasSum_ofReal.mpr (hasSum_int_evenKernel ((r : ℝ) / M) (by positivity))
  have h7 := h3.prod_fiberwise (g := fun r : Fin M => cexp (π * I * (r : ℂ) ^ 2 / M) *
        (evenKernel ((r : ℝ) / M : ℝ) (ε * (M : ℝ) ^ 2) : ℂ)) (by
    intro r
    refine (h6 r).congr_fun ?_
    intro n
    simp [Int.divModEquiv_symm_apply])
  exact h7.unique (hasSum_fintype _)

theorem jacobiTheta_sub_even (M : ℕ) (hM : Even M) (τ : ℂ) :
    jacobiTheta (-(M : ℂ) + τ) = jacobiTheta τ := by
  obtain ⟨q, rfl⟩ := hM
  induction q with
  | zero => simp
  | succ q ih =>
    rw [← ih, ← jacobiTheta_two_add (-(((q + 1 + (q + 1) : ℕ)) : ℂ) + τ)]
    congr 1; push_cast; ring

theorem jacobiTheta_inv (τ : ℂ) :
    jacobiTheta τ = 1 / (-I * τ) ^ (1 / 2 : ℂ) * jacobiTheta (-1 / τ) := by
  have := jacobiTheta₂_functional_equation 0 τ
  simpa [jacobiTheta_eq_jacobiTheta₂] using this

/-- **Quadratic Gauss sum, even denominator**, with its phase. -/
theorem gaussSum_even (M : ℕ) (hM : Even M) (hpos : 0 < M) :
    ∑ r : Fin M, cexp (π * I * (r : ℂ) ^ 2 / M) = cexp (π * I / 4) * (√M : ℝ) := by
  have : NeZero M := ⟨hpos.ne'⟩
  have hMR : (0 : ℝ) < M := by exact_mod_cast hpos
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  -- first evaluation of the limit
  have L1 : Tendsto (fun ε : ℝ => ((√ε * M : ℝ) : ℂ) * jacobiTheta (1 / (M : ℂ) + I * ε))
      (𝓝[>] 0) (𝓝 (∑ r : Fin M, cexp (π * I * (r : ℂ) ^ 2 / M))) := by
    have hk : ∀ a : UnitAddCircle, Tendsto (fun ε : ℝ => √ε * M * evenKernel a (ε * (M : ℝ) ^ 2))
        (𝓝[>] 0) (𝓝 1) := by
      intro a
      obtain ⟨p, hp, hO⟩ := isBigO_atTop_cosKernel_sub a
      have h0 : Tendsto (fun x => cosKernel a x - 1) atTop (𝓝 0) := by
        refine hO.trans_tendsto ?_
        have : Tendsto (fun x : ℝ => p * x) atTop atTop := tendsto_id.const_mul_atTop hp
        exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp this).congr fun x => by
          simp [Function.comp]
      have h1 : Tendsto (cosKernel a) atTop (𝓝 1) := by simpa using h0.add_const 1
      have h2 : Tendsto (fun ε : ℝ => 1 / (ε * (M : ℝ) ^ 2)) (𝓝[>] 0) atTop := by
        have := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop
          (show 0 < ((M : ℝ) ^ 2)⁻¹ by positivity)
        refine this.congr fun ε => ?_
        rw [one_div, mul_inv, mul_comm]
      refine (h1.comp h2).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε : 0 < ε := hε
      rw [evenKernel_functional_equation, ← Real.sqrt_eq_rpow, Real.sqrt_mul hε.le,
        Real.sqrt_sq hMR.le]
      have : √ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
      simp only [Function.comp]
      field_simp
    have : Tendsto (fun ε : ℝ => ∑ r : Fin M, cexp (π * I * (r : ℂ) ^ 2 / M) *
        ((√ε * M * evenKernel ((r : ℝ) / M : ℝ) (ε * (M : ℝ) ^ 2) : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 (∑ r : Fin M, cexp (π * I * (r : ℂ) ^ 2 / M) * ((1 : ℝ) : ℂ))) :=
      tendsto_finsetSum _ fun r _ =>
        ((continuous_ofReal.tendsto _).comp (hk _)).const_mul _
    simp only [ofReal_one, mul_one] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [jacobiTheta_near_cusp M hM hε, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    push_cast; ring
  -- second evaluation of the limit
  let w : ℝ → ℂ := fun ε => 1 / (1 + I * (M * ε))
  have hwne : ∀ ε : ℝ, (1 + I * (M * ε) : ℂ) ≠ 0 := by
    intro ε h
    have := congrArg Complex.re h
    simp at this
  have hform : ∀ ε : ℝ, 0 < ε →
      ((√ε * M : ℝ) : ℂ) * jacobiTheta (1 / (M : ℂ) + I * ε) =
      1 / (-I * (1 / (M : ℂ) + I * ε)) ^ (1 / 2 : ℂ) * (1 / (w ε) ^ (1 / 2 : ℂ)) *
        jacobiTheta (-(1 / (M : ℂ)) + I * (1 / (M ^ 2 * ε) : ℝ)) := by
    intro ε hε
    have hε0 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
    have hw := hwne ε
    have hτ : (1 / (M : ℂ) + I * ε) ≠ 0 := by
      intro h; apply hw
      have : (1 + I * (M * ε) : ℂ) = M * (1 / (M : ℂ) + I * ε) := by field_simp
      rw [this, h, mul_zero]
    set δ : ℂ := I * (M ^ 2 * ε * w ε) with hδ
    have hw0 : w ε ≠ 0 := one_div_ne_zero hw
    have hδ0 : δ ≠ 0 := by
      rw [hδ]; exact mul_ne_zero I_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hM0) hε0) hw0)
    have e1 : -1 / (1 / (M : ℂ) + I * ε) = -(M : ℂ) + δ := by
      have h8 : (1 / (M : ℂ) + I * ε) = (1 + I * (M * ε)) / M := by field_simp
      rw [h8, hδ]; simp only [w]
      rw [neg_div, one_div_div, div_eq_mul_inv, one_div]
      linear_combination (-(M : ℂ)) * mul_inv_cancel₀ hw
    have e2 : -1 / δ = -(1 / (M : ℂ)) + I * (1 / (M ^ 2 * ε) : ℝ) := by
      rw [hδ]; simp only [w]; push_cast
      field_simp
      linear_combination (-1 : ℂ) * I_sq
    have e3 : (-I * δ) ^ (1 / 2 : ℂ) = ((√ε * M : ℝ) : ℂ) * (w ε) ^ (1 / 2 : ℂ) := by
      have hr : (0 : ℝ) < M ^ 2 * ε := by positivity
      have : -I * δ = ((M ^ 2 * ε : ℝ) : ℂ) * w ε := by
        rw [hδ]; push_cast; linear_combination (-(M ^ 2 * ε * w ε : ℂ)) * I_sq
      have hr0 : ((M ^ 2 * ε : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      have hsq : (√ε * M : ℝ) = Real.exp (Real.log (M ^ 2 * ε) * (1 / 2)) := by
        rw [← Real.rpow_def_of_pos hr, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity),
          Real.sqrt_sq hMR.le, mul_comm]
      rw [this, cpow_def_of_ne_zero (mul_ne_zero hr0 hw0), cpow_def_of_ne_zero hw0,
        Complex.log_ofReal_mul hr hw0, add_mul, Complex.exp_add, hsq]
      push_cast
      rfl
    rw [jacobiTheta_inv, e1, jacobiTheta_sub_even M hM, jacobiTheta_inv δ, e2, e3]
    have hs : ((√ε * M : ℝ) : ℂ) ≠ 0 := by
      have : √ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
      exact_mod_cast mul_ne_zero this hMR.ne'
    have hwp : (w ε) ^ (1 / 2 : ℂ) ≠ 0 := by simp [cpow_eq_zero_iff, hw0]
    field_simp
  have L2 : Tendsto (fun ε : ℝ => ((√ε * M : ℝ) : ℂ) * jacobiTheta (1 / (M : ℂ) + I * ε))
      (𝓝[>] 0) (𝓝 (1 / (-I * (1 / (M : ℂ))) ^ (1 / 2 : ℂ) * (1 / (1 : ℂ) ^ (1 / 2 : ℂ)) * 1)) := by
    have hsl : (-I * (1 / (M : ℂ))) ∈ slitPlane := by
      right
      have : (-I * (1 / (M : ℂ))) = ((1 / M : ℝ) : ℂ) * (-I) := by push_cast; ring
      rw [this, im_ofReal_mul]
      simp [hpos.ne']
    have hid : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have := (continuous_ofReal.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    have t1 : Tendsto (fun ε : ℝ => (-I * (1 / (M : ℂ) + I * ε))) (𝓝[>] 0)
        (𝓝 (-I * (1 / (M : ℂ)))) := by
      have := ((hid.const_mul I).const_add (1 / (M : ℂ))).const_mul (-I)
      simpa using this
    have t2 : Tendsto w (𝓝[>] 0) (𝓝 1) := by
      have := ((((hid.const_mul (M : ℂ)).const_mul I).const_add 1).inv₀ (by simp))
      simpa [w] using this
    have p1 := t1.cpow (tendsto_const_nhds (x := (1 / 2 : ℂ))) hsl
    have p2 := t2.cpow (tendsto_const_nhds (x := (1 / 2 : ℂ))) one_mem_slitPlane
    have t3 : Tendsto (fun ε : ℝ => jacobiTheta (-(1 / (M : ℂ)) + I * (1 / (M ^ 2 * ε) : ℝ)))
        (𝓝[>] 0) (𝓝 1) := by
      have him : ∀ ε : ℝ, (-(1 / (M : ℂ)) + I * (1 / (M ^ 2 * ε) : ℝ)).im = 1 / (M ^ 2 * ε) := by
        intro ε
        have : (-(1 / (M : ℂ)) + I * (1 / (M ^ 2 * ε) : ℝ)) =
          ((-(1 / M) : ℝ) : ℂ) + ((1 / (M ^ 2 * ε) : ℝ) : ℂ) * I := by push_cast; ring
        rw [this]; simp only [add_im, ofReal_im, zero_add, im_ofReal_mul, I_im, mul_one]
      have h2 : Tendsto (fun ε : ℝ => 1 / ((M : ℝ) ^ 2 * ε)) (𝓝[>] 0) atTop := by
        have := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop
          (show 0 < ((M : ℝ) ^ 2)⁻¹ by positivity)
        refine this.congr fun ε => ?_
        rw [one_div, mul_inv]
      have hc : Tendsto (fun ε : ℝ => (-(1 / (M : ℂ)) + I * (1 / (M ^ 2 * ε) : ℝ)))
          (𝓝[>] 0) (comap im atTop) := by
        rw [tendsto_comap_iff]
        exact h2.congr fun ε => (him ε).symm
      have h0 : Tendsto (fun τ => jacobiTheta τ - 1) (comap im atTop) (𝓝 0) := by
        refine isBigO_at_im_infty_jacobiTheta_sub_one.trans_tendsto ?_
        have : Tendsto (fun x : ℝ => π * x) atTop atTop := tendsto_id.const_mul_atTop Real.pi_pos
        have h9 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp this).comp
          (tendsto_comap (f := im) (x := atTop))
        simpa [Function.comp_def] using h9
      simpa using (h0.comp hc).add_const 1
    have hne : (-I * (1 / (M : ℂ))) ^ (1 / 2 : ℂ) ≠ 0 := by
      simp [cpow_eq_zero_iff, hpos.ne']
    have q := ((p1.inv₀ hne).mul (p2.inv₀ (by simp))).mul t3
    simp only [one_div] at q ⊢
    refine q.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have := hform ε hε
    simp only [one_div] at this
    exact this.symm
  rw [tendsto_nhds_unique L1 L2]
  have hlast : (-I * (1 / (M : ℂ))) ^ (1 / 2 : ℂ) = cexp (-(π * I / 4)) * ((√M : ℝ) : ℂ)⁻¹ := by
    have hr : (0 : ℝ) < 1 / M := by positivity
    have e : (-I * (1 / (M : ℂ))) = ((1 / M : ℝ) : ℂ) * (-I) := by push_cast; ring
    have hsq : (√M : ℝ)⁻¹ = Real.exp (Real.log (1 / M) * (1 / 2)) := by
      rw [← Real.rpow_def_of_pos hr, ← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv]
    have hI : (-I : ℂ) ≠ 0 := neg_ne_zero.mpr I_ne_zero
    rw [e, cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast hr.ne') hI),
      Complex.log_ofReal_mul hr hI, Complex.log_neg_I, ← ofReal_inv, hsq, ofReal_exp,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hlast]
  have hs : ((√M : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hMR).ne'
  rw [Complex.exp_neg]
  have := Complex.exp_ne_zero (π * I / 4)
  simp only [one_cpow]
  field_simp

end SKEFTHawking.GaussSumEven
