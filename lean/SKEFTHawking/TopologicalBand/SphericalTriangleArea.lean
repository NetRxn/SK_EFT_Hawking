import SKEFTHawking.TopologicalBand.BlochProjectorPhase
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Oriented area of a normalized affine spherical triangle

The affine simplex is parameterized on the unit square by the barycentric weights
`1 - s`, `s * (1 - t)`, and `s * t`. A common open hemisphere keeps the affine
point nonzero throughout the square, so its normalization pulls back the sphere's
outward-oriented area form. The formulas for unit vertices evaluate this signed
pullback integral in the order of the three vertices.

The radial integral uses a real antiderivative. The remaining edge integral uses
the derivative of the principal complex argument. The proof keeps the entire edge
path in the slit plane, including when its imaginary part vanishes.
-/

namespace SKEFTHawking.TopologicalBand

open Matrix SKEFTHawking.Topological

noncomputable section

section RadialIntegral

private def radialSq (k L s : ℝ) : ℝ := 1 + 2 * k * s + L * s ^ 2

private def radialNorm (k L s : ℝ) : ℝ := Real.sqrt (radialSq k L s)

private def radialDot (k s : ℝ) : ℝ := 1 + k * s

private def radialAreaPrimitive (k L s : ℝ) : ℝ :=
  s ^ 2 / (radialNorm k L s * (radialNorm k L s + radialDot k s))

private theorem hasDerivAt_radialNorm {k L s : ℝ} (hq : 0 < radialSq k L s) :
    HasDerivAt (radialNorm k L) ((k + L * s) / radialNorm k L s) s := by
  have hid := hasDerivAt_id s
  have hd : HasDerivAt (radialSq k L) (2 * k + L * (2 * s)) s := by
    exact (((hid.const_mul (2 * k)).const_add 1).add ((hid.pow 2).const_mul L)).congr_deriv
      (by norm_num)
  have hr : 0 < radialNorm k L s := Real.sqrt_pos.2 hq
  have hh := (Real.hasDerivAt_sqrt hq.ne').comp s hd
  change HasDerivAt (radialNorm k L)
    (1 / (2 * radialNorm k L s) * (2 * k + L * (2 * s))) s at hh
  have heq : 1 / (2 * radialNorm k L s) * (2 * k + L * (2 * s)) =
      (k + L * s) / radialNorm k L s := by
    field_simp [hr.ne']
  rwa [heq] at hh

private theorem radial_fraction_deriv {s r l p k : ℝ} (hr : r ≠ 0) (hrl : r + l ≠ 0)
    (h₁ : s * r * p = r ^ 2 - l) (h₂ : s * k = l - 1) :
    (2 * s * (r * (r + l)) - s ^ 2 * (p * (r + l) + r * (p + k))) /
        (r * (r + l)) ^ 2 = s / r ^ 3 := by
  calc
    _ = s * (2 * r ^ 2 * (r + l) - (s * r * p) * (2 * r + l) -
        r ^ 2 * (s * k)) / (r ^ 3 * (r + l) ^ 2) := by
      field_simp [hr, hrl]
      ring
    _ = s / r ^ 3 := by
      rw [h₁, h₂]
      field_simp [hr, hrl]
      ring

private theorem hasDerivAt_radialAreaPrimitive {k L s : ℝ}
    (hq : 0 < radialSq k L s) (hpos : 0 < radialNorm k L s + radialDot k s) :
    HasDerivAt (radialAreaPrimitive k L) (s / radialNorm k L s ^ 3) s := by
  have hr : 0 < radialNorm k L s := Real.sqrt_pos.2 hq
  have hn := hasDerivAt_radialNorm hq
  have hl : HasDerivAt (radialDot k) k s := by
    exact (((hasDerivAt_id s).const_mul k).const_add 1).congr_deriv (by ring)
  have hd := ((hasDerivAt_id s).pow 2).div (hn.mul (hn.add hl)) (mul_ne_zero hr.ne' hpos.ne')
  have hsquare : radialNorm k L s ^ 2 = radialSq k L s := Real.sq_sqrt hq.le
  have h₁ : s * radialNorm k L s * ((k + L * s) / radialNorm k L s) =
      radialNorm k L s ^ 2 - radialDot k s := by
    rw [hsquare]
    unfold radialSq radialDot
    field_simp [hr.ne']
    ring
  have h₂ : s * k = radialDot k s - 1 := by unfold radialDot; ring
  have heq := radial_fraction_deriv hr.ne' hpos.ne' h₁ h₂
  change HasDerivAt (radialAreaPrimitive k L) _ s at hd
  simp only [Nat.cast_ofNat, Nat.reduceSub, id_eq, pow_one, mul_one, Pi.pow_apply,
    Pi.mul_apply, Pi.add_apply] at hd
  rwa [heq] at hd

private theorem radialAreaIntegral {k L : ℝ}
    (hn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < radialSq k L s)
    (hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < radialNorm k L s + radialDot k s) :
    (∫ s in (0 : ℝ)..1, s / radialNorm k L s ^ 3) =
      1 / (radialNorm k L 1 * (radialNorm k L 1 + radialDot k 1)) := by
  have hinterval : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (radialAreaPrimitive k L) (s / radialNorm k L s ^ 3) s := by
    intro s hs
    rw [hinterval] at hs
    exact hasDerivAt_radialAreaPrimitive (hn s hs) (hd s hs)
  have hcont : ContinuousOn (fun s => s / radialNorm k L s ^ 3) (Set.uIcc 0 1) := by
    refine continuous_id.continuousOn.div ?_ ?_
    · exact ((Real.continuous_sqrt.comp (by unfold radialSq; fun_prop)).pow 3).continuousOn
    · intro s hs
      rw [hinterval] at hs
      exact pow_ne_zero _ (Real.sqrt_pos.2 (hn s hs)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp [radialAreaPrimitive]

end RadialIntegral

section EdgeIntegral

private def edgeNorm (γ t : ℝ) : ℝ := radialNorm (γ - 1) (2 * (1 - γ)) t

private def edgeDotA (α β t : ℝ) : ℝ := α + (β - α) * t

private def edgeDotB (γ t : ℝ) : ℝ := radialDot (γ - 1) t

private def edgeReal (α β γ t : ℝ) : ℝ :=
  (1 + α) * edgeNorm γ t + edgeDotA α β t + edgeDotB γ t

private def edgeValue (α β γ T t : ℝ) : ℂ :=
  (edgeReal α β γ t : ℂ) + ((t * T : ℝ) : ℂ) * Complex.I

private theorem edgeValue_normSq {α β γ T t : ℝ}
    (hq : 0 ≤ radialSq (γ - 1) (2 * (1 - γ)) t)
    (hG : T ^ 2 = 1 + 2 * α * β * γ - α ^ 2 - β ^ 2 - γ ^ 2) :
    Complex.normSq (edgeValue α β γ T t) =
      2 * (1 + α) * (edgeNorm γ t + edgeDotB γ t) *
        (edgeNorm γ t + edgeDotA α β t) := by
  have hs : edgeNorm γ t ^ 2 = radialSq (γ - 1) (2 * (1 - γ)) t := Real.sq_sqrt hq
  simp only [edgeValue, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, mul_zero, sub_zero, add_zero, zero_add, mul_one, edgeReal]
  unfold edgeDotA edgeDotB radialDot radialSq at *
  linear_combination (α ^ 2 - 1) * hs + t ^ 2 * hG

private theorem hasDerivAt_edgeValue {α β γ T t : ℝ}
    (hq : 0 < radialSq (γ - 1) (2 * (1 - γ)) t) :
    HasDerivAt (edgeValue α β γ T)
      (((1 + α) * ((γ - 1 + 2 * (1 - γ) * t) / edgeNorm γ t) +
          (β - α) + (γ - 1) : ℝ) + (T : ℂ) * Complex.I) t := by
  have ha : HasDerivAt (edgeDotA α β) (β - α) t :=
    ((hasDerivAt_const_mul (x := t) (β - α)).const_add α)
  have hb : HasDerivAt (edgeDotB γ) (γ - 1) t :=
    ((hasDerivAt_const_mul (x := t) (γ - 1)).const_add 1)
  have hn := (hasDerivAt_radialNorm hq).const_mul (1 + α)
  have hreal := HasDerivAt.ofReal_comp ((hn.add ha).add hb)
  have him := (HasDerivAt.ofReal_comp ((hasDerivAt_id t).mul_const T)).mul_const Complex.I
  exact (hreal.add him).congr_deriv (by simp [edgeNorm])

private theorem hasDerivAt_edgeArg {α β γ T t : ℝ}
    (hq : 0 < radialSq (γ - 1) (2 * (1 - γ)) t)
    (hG : T ^ 2 = 1 + 2 * α * β * γ - α ^ 2 - β ^ 2 - γ ^ 2)
    (hα : 0 < 1 + α) (ha : 0 < edgeNorm γ t + edgeDotA α β t)
    (hb : 0 < edgeNorm γ t + edgeDotB γ t)
    (hslit : edgeValue α β γ T t ∈ Complex.slitPlane) :
    HasDerivAt (fun t => (edgeValue α β γ T t).arg)
      (T / (2 * edgeNorm γ t * (edgeNorm γ t + edgeDotA α β t))) t := by
  have hr : 0 < edgeNorm γ t := Real.sqrt_pos.2 hq
  have hs : edgeNorm γ t ^ 2 = radialSq (γ - 1) (2 * (1 - γ)) t := Real.sq_sqrt hq.le
  let P := (γ - 1 + 2 * (1 - γ) * t) / edgeNorm γ t
  have htP : edgeNorm γ t - t * P = edgeDotB γ t / edgeNorm γ t := by
    unfold P
    field_simp [hr.ne']
    unfold edgeDotB radialDot radialSq at *
    linear_combination hs
  have hd := (hasDerivAt_edgeValue (α := α) (β := β) (T := T) hq).clog_real hslit
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd
  have harg : (Complex.imCLM ∘ fun x => Complex.log (edgeValue α β γ T x)) =
      fun x => (edgeValue α β γ T x).arg := funext fun x => Complex.log_im _
  rw [harg] at him
  apply him.congr_deriv
  change ((_ / edgeValue α β γ T t : ℂ)).im = _
  rw [Complex.div_im, edgeValue_normSq hq.le hG]
  simp only [edgeValue, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_zero, sub_zero, add_zero, zero_add, mul_one]
  rw [← sub_div]
  change (T * edgeReal α β γ t -
    ((1 + α) * P + (β - α) + (γ - 1)) * (t * T)) /
      (2 * (1 + α) * (edgeNorm γ t + edgeDotB γ t) *
        (edgeNorm γ t + edgeDotA α β t)) = _
  have hn : T * edgeReal α β γ t -
      ((1 + α) * P + (β - α) + (γ - 1)) * (t * T) =
        T * (1 + α) * (edgeNorm γ t - t * P + 1) := by
    unfold edgeReal edgeDotA edgeDotB radialDot
    ring
  rw [hn, htP]
  field_simp [hr.ne', ha.ne', hb.ne', hα.ne']
  ring

private theorem edgeValue_zero (α β γ T : ℝ) :
    edgeValue α β γ T 0 = ((2 * (1 + α) : ℝ) : ℂ) := by
  simp [edgeValue, edgeReal, edgeNorm, radialNorm, radialSq, edgeDotA, edgeDotB, radialDot]
  ring

private theorem continuous_edgeReal (α β γ : ℝ) : Continuous (edgeReal α β γ) := by
  unfold edgeReal edgeNorm radialNorm radialSq edgeDotA edgeDotB radialDot
  fun_prop

private theorem edgeValue_slitPlane {α β γ T : ℝ}
    (hG : T ^ 2 = 1 + 2 * α * β * γ - α ^ 2 - β ^ 2 - γ ^ 2)
    (hα : 0 < 1 + α)
    (hq : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < radialSq (γ - 1) (2 * (1 - γ)) t)
    (ha : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < edgeNorm γ t + edgeDotA α β t)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < edgeNorm γ t + edgeDotB γ t) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, edgeValue α β γ T t ∈ Complex.slitPlane := by
  intro t ht
  rw [Complex.mem_slitPlane_iff]
  have origin : 0 < edgeReal α β γ 0 := by
    have h := congrArg Complex.re (edgeValue_zero α β γ T)
    have h' : edgeReal α β γ 0 = 2 * (1 + α) := by simpa [edgeValue] using h
    rw [h']
    positivity
  have hre (x : ℝ) : (edgeValue α β γ T x).re = edgeReal α β γ x := by
    simp [edgeValue]
  have him (x : ℝ) : (edgeValue α β γ T x).im = x * T := by
    simp [edgeValue]
  by_cases hT : T = 0
  · left
    rw [hre]
    by_contra! hnonpos
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' ht.1
      (continuous_edgeReal α β γ).continuousOn
      (show 0 ∈ Set.Icc (edgeReal α β γ t) (edgeReal α β γ 0) from ⟨hnonpos, origin.le⟩)
    have hx' : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans ht.2⟩
    have hz := edgeValue_normSq (hq x hx').le hG
    rw [Complex.normSq_apply, hre, him, hT, hx0] at hz
    have hpos : 0 < 2 * (1 + α) * (edgeNorm γ x + edgeDotB γ x) *
        (edgeNorm γ x + edgeDotA α β x) :=
      mul_pos (mul_pos (mul_pos (by norm_num) hα) (hb x hx')) (ha x hx')
    simp only [mul_zero, zero_add] at hz
    exact hpos.ne' hz.symm
  · rcases eq_or_lt_of_le ht.1 with hz | htp
    · left
      rwa [hre, ← hz]
    · right
      rw [him]
      exact mul_ne_zero htp.ne' hT

private theorem edgeAreaIntegral {α β γ T : ℝ}
    (hG : T ^ 2 = 1 + 2 * α * β * γ - α ^ 2 - β ^ 2 - γ ^ 2)
    (hα : 0 < 1 + α)
    (hq : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < radialSq (γ - 1) (2 * (1 - γ)) t)
    (ha : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < edgeNorm γ t + edgeDotA α β t)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < edgeNorm γ t + edgeDotB γ t) :
    (∫ t in (0 : ℝ)..1, T / (edgeNorm γ t * (edgeNorm γ t + edgeDotA α β t))) =
      2 * (edgeValue α β γ T 1).arg := by
  let d := fun t => T / (2 * edgeNorm γ t * (edgeNorm γ t + edgeDotA α β t))
  have hinterval : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => (edgeValue α β γ T t).arg) (d t) t := by
    intro t ht
    rw [hinterval] at ht
    exact hasDerivAt_edgeArg (hq t ht) hG hα (ha t ht) (hb t ht)
      (edgeValue_slitPlane hG hα hq ha hb t ht)
  have hn : Continuous (edgeNorm γ) := by
    unfold edgeNorm radialNorm radialSq
    fun_prop
  have hdot : Continuous (edgeDotA α β) := by
    unfold edgeDotA
    fun_prop
  have hc : ContinuousOn d (Set.uIcc 0 1) := by
    refine continuous_const.continuousOn.div
      (((continuous_const.mul hn).mul (hn.add hdot)).continuousOn) ?_
    intro t ht
    rw [hinterval] at ht
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Real.sqrt_pos.2 (hq t ht)).ne')
      (ha t ht).ne'
  have hzero : (edgeValue α β γ T 0).arg = 0 := by
    rw [edgeValue_zero]
    exact Complex.arg_ofReal_of_nonneg (by positivity)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hc.intervalIntegrable
  rw [hzero, sub_zero] at hFTC
  have hscale (t : ℝ) : T / (edgeNorm γ t * (edgeNorm γ t + edgeDotA α β t)) = 2 * d t := by
    by_cases hr : edgeNorm γ t = 0
    · simp [d, hr]
    by_cases hs : edgeNorm γ t + edgeDotA α β t = 0
    · simp [d, hs, mul_assoc]
    unfold d
    field_simp [hr, hs]
  simp_rw [hscale, intervalIntegral.integral_const_mul, hFTC]

end EdgeIntegral

section TriangleGeometry

private abbrev Vec3 := Fin 3 → ℝ

private def affineSegment (a b : Vec3) (s : ℝ) : Vec3 := a + s • (b - a)

private def vnorm (a : Vec3) : ℝ := Real.sqrt (dNormSq a)

private def triple (a b c : Vec3) : ℝ := a ⬝ᵥ (b ⨯₃ c)

private theorem norm_pos_of_hemisphere {u a : Vec3} (h : 0 < u ⬝ᵥ a) : 0 < vnorm a := by
  apply blochPauli_gap_pos
  intro ha
  rw [ha, dotProduct_zero] at h
  exact (lt_irrefl 0) h

private theorem dot_affineSegment (u a b : Vec3) (s : ℝ) :
    u ⬝ᵥ affineSegment a b s = (1 - s) * (u ⬝ᵥ a) + s * (u ⬝ᵥ b) := by
  simp [affineSegment, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
  ring

private theorem affineSegment_in_hemisphere {u a b : Vec3} {s : ℝ}
    (ha : 0 < u ⬝ᵥ a) (hb : 0 < u ⬝ᵥ b) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 < u ⬝ᵥ affineSegment a b s := by
  rw [dot_affineSegment]
  rcases eq_or_lt_of_le hs.1 with hs0 | hspos
  · simpa [← hs0] using ha
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) ha.le) (mul_pos hspos hb)

private theorem dNormSq_affineSegment {a b : Vec3} (ha : dNormSq a = 1) (s : ℝ) :
    dNormSq (affineSegment a b s) = radialSq (a ⬝ᵥ b - 1) (dNormSq (b - a)) s := by
  simp [dNormSq, affineSegment, radialSq, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
  unfold dNormSq at ha
  linear_combination (1 - 2 * s) * ha

private theorem norm_plus_dot_pos {u a z : Vec3} (ha : dNormSq a = 1)
    (hUa : 0 < u ⬝ᵥ a) (hUz : 0 < u ⬝ᵥ z) :
    0 < vnorm z + a ⬝ᵥ z := by
  have hr := norm_pos_of_hemisphere hUz
  have hu : 0 < u ⬝ᵥ (z + vnorm z • a) := by
    rw [dotProduct_add, dotProduct_smul]
    exact add_pos hUz (mul_pos hr hUa)
  have hp := Real.sqrt_pos.mp (norm_pos_of_hemisphere hu)
  have hs : vnorm z ^ 2 = dNormSq z := Real.sq_sqrt (dNormSq_nonneg _)
  have hn : dNormSq (z + vnorm z • a) = 2 * vnorm z * (vnorm z + a ⬝ᵥ z) := by
    calc
      _ = dNormSq z + 2 * vnorm z * (a ⬝ᵥ z) + vnorm z ^ 2 * dNormSq a := by
        simp [dNormSq, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
        ring
      _ = _ := by rw [← hs, ha]; ring
  rw [hn] at hp
  exact (mul_pos_iff_of_pos_left (mul_pos (by norm_num) hr)).mp hp

private theorem unit_gram {a b c : Vec3}
    (ha : dNormSq a = 1) (hb : dNormSq b = 1) (hc : dNormSq c = 1) :
    triple a b c ^ 2 =
      1 + 2 * (a ⬝ᵥ b) * (a ⬝ᵥ c) * (b ⬝ᵥ c) -
      (a ⬝ᵥ b) ^ 2 - (a ⬝ᵥ c) ^ 2 - (b ⬝ᵥ c) ^ 2 := by
  have h : triple a b c ^ 2 =
      dNormSq a * dNormSq b * dNormSq c +
        2 * (a ⬝ᵥ b) * (a ⬝ᵥ c) * (b ⬝ᵥ c) -
        dNormSq c * (a ⬝ᵥ b) ^ 2 - dNormSq b * (a ⬝ᵥ c) ^ 2 -
          dNormSq a * (b ⬝ᵥ c) ^ 2 := by
    simp [triple, dNormSq, dotProduct, Fin.sum_univ_three, cross_apply]
    ring
  simpa [ha, hb, hc] using h

private theorem unit_edge_norm {b c : Vec3} (hb : dNormSq b = 1) (hc : dNormSq c = 1)
    (t : ℝ) : vnorm (affineSegment b c t) = edgeNorm (b ⬝ᵥ c) t := by
  have h : dNormSq (c - b) = 2 * (1 - b ⬝ᵥ c) := by
    simp [dNormSq, dotProduct, Fin.sum_univ_three]
    unfold dNormSq at hb hc
    linear_combination hb + hc
  unfold vnorm edgeNorm radialNorm
  rw [dNormSq_affineSegment hb, h]

private theorem unit_edge_dotB {b c : Vec3} (hb : dNormSq b = 1) (t : ℝ) :
    b ⬝ᵥ affineSegment b c t = edgeDotB (b ⬝ᵥ c) t := by
  have hh : b ⬝ᵥ b = 1 := by
    simpa [dNormSq, dotProduct, Fin.sum_univ_three, sq] using hb
  rw [dot_affineSegment, hh]
  unfold edgeDotB radialDot
  ring

private theorem edge_dotA {a b c : Vec3} (t : ℝ) :
    a ⬝ᵥ affineSegment b c t = edgeDotA (a ⬝ᵥ b) (a ⬝ᵥ c) t := by
  rw [dot_affineSegment]
  unfold edgeDotA
  ring

private theorem unit_pair_dot_pos {u a b : Vec3}
    (ha : dNormSq a = 1) (hb : dNormSq b = 1)
    (hUa : 0 < u ⬝ᵥ a) (hUb : 0 < u ⬝ᵥ b) :
    0 < 1 + a ⬝ᵥ b := by
  have hnorm : vnorm b = 1 := by simp [vnorm, hb]
  simpa only [hnorm] using norm_plus_dot_pos ha hUa hUb

private theorem unit_edge_terminal {a b c : Vec3} :
    edgeValue (a ⬝ᵥ b) (a ⬝ᵥ c) (b ⬝ᵥ c) (triple a b c) 1 =
      vanVleckNumber a b c := by
  have hq : radialSq (b ⬝ᵥ c - 1) (2 * (1 - b ⬝ᵥ c)) 1 = 1 := by
    unfold radialSq
    ring
  have hn : edgeNorm (b ⬝ᵥ c) 1 = 1 := by simp [edgeNorm, radialNorm, hq]
  have hcomm : c ⬝ᵥ a = a ⬝ᵥ c := dotProduct_comm _ _
  apply Complex.ext
  · simp [edgeValue, edgeReal, hn, edgeDotA, edgeDotB, radialDot, vanVleckNumber, hcomm]
    ring
  · simp [edgeValue, vanVleckNumber, triple]

end TriangleGeometry

section AreaDensity

private def trianglePoint (a b c : Vec3) (s t : ℝ) : Vec3 :=
  affineSegment a (affineSegment b c t) s

/-- Radial normalization of the ordered affine simplex with barycentric weights
`1 - s`, `s * (1 - t)`, and `s * t`. For square parameters in `[0,1]²`,
a common open hemisphere of the vertices ensures a nonzero normalizing norm. -/
def normalizedAffineTriangle (a b c : Fin 3 → ℝ) (s t : ℝ) : Fin 3 → ℝ :=
  fun i => trianglePoint a b c s t i / vnorm (trianglePoint a b c s t)

private def triangleSphereDensity (a b c : Vec3) (s t : ℝ) : ℝ :=
  triple (normalizedAffineTriangle a b c s t)
    (fun i => deriv (fun x => normalizedAffineTriangle a b c x t i) s)
    (fun i => deriv (fun y => normalizedAffineTriangle a b c s y i) t)

private theorem determinant_normed_derivatives (z v w : Vec3) {r : ℝ} (hr : r ≠ 0)
    (dr dq : ℝ) :
    triple (fun i => z i / r)
      (fun i => (v i * r - z i * dr) / r ^ 2)
      (fun i => (w i * r - z i * dq) / r ^ 2) =
      triple z v w / r ^ 3 := by
  simp only [triple, dotProduct, Fin.sum_univ_three, cross_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp [hr]
  ring

private theorem determinant_affine_derivatives (a b c : Vec3) (s t : ℝ) :
    triple (trianglePoint a b c s t) (affineSegment b c t - a) (s • (c - b)) =
      s * triple a b c := by
  simp [triple, trianglePoint, affineSegment, dotProduct, Fin.sum_univ_three, cross_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

private theorem triangleSphereDensity_eq {u a b c : Vec3} (ha : 0 < u ⬝ᵥ a)
    (hb : 0 < u ⬝ᵥ b) (hc : 0 < u ⬝ᵥ c) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    triangleSphereDensity a b c s t =
      s * triple a b c / vnorm (trianglePoint a b c s t) ^ 3 := by
  let z := trianglePoint a b c s t
  have hu : 0 < u ⬝ᵥ z :=
    affineSegment_in_hemisphere ha (affineSegment_in_hemisphere hb hc ht) hs
  have hr := norm_pos_of_hemisphere hu
  have hnorm : 0 < dNormSq z := Real.sqrt_pos.mp hr
  have hx : DifferentiableAt ℝ (fun x => vnorm (trianglePoint a b c x t)) s := by
    have hq : DifferentiableAt ℝ (fun x => dNormSq (trianglePoint a b c x t)) s := by
      unfold trianglePoint affineSegment dNormSq
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    exact (Real.hasDerivAt_sqrt hnorm.ne').differentiableAt.comp s hq
  have hy : DifferentiableAt ℝ (fun y => vnorm (trianglePoint a b c s y)) t := by
    have hq : DifferentiableAt ℝ (fun y => dNormSq (trianglePoint a b c s y)) t := by
      unfold trianglePoint affineSegment dNormSq
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    exact (Real.hasDerivAt_sqrt hnorm.ne').differentiableAt.comp t hq
  have hX (i : Fin 3) : HasDerivAt (fun x => trianglePoint a b c x t i)
      ((affineSegment b c t - a) i) s :=
    (((hasDerivAt_id' s).mul_const ((affineSegment b c t - a) i)).const_add (a i)).congr_deriv
      (by ring)
  have hY (i : Fin 3) : HasDerivAt (fun y => trianglePoint a b c s y i)
      ((s • (c - b)) i) t := by
    have hh := ((hasDerivAt_id' t).mul_const ((c - b) i)).const_add (b i)
    exact (((hh.sub (hasDerivAt_const t (a i))).const_mul s).const_add (a i)).congr_deriv
      (by simp [Pi.smul_apply, smul_eq_mul])
  have hs' : (fun i => deriv (fun x => normalizedAffineTriangle a b c x t i) s) =
      (fun i => (((affineSegment b c t - a) i) * vnorm z -
        z i * deriv (fun x => vnorm (trianglePoint a b c x t)) s) / vnorm z ^ 2) :=
    funext fun i => ((hX i).fun_div hx.hasDerivAt hr.ne').deriv
  have ht' : (fun i => deriv (fun x => normalizedAffineTriangle a b c s x i) t) =
      (fun i => (((s • (c - b)) i) * vnorm z -
        z i * deriv (fun x => vnorm (trianglePoint a b c s x)) t) / vnorm z ^ 2) :=
    funext fun i => ((hY i).fun_div hy.hasDerivAt hr.ne').deriv
  rw [triangleSphereDensity, hs', ht']
  change triple (fun i => z i / vnorm z) _ _ = _
  rw [determinant_normed_derivatives z _ _ hr.ne', determinant_affine_derivatives]

end AreaDensity

section AreaFormula

/-- The signed pullback integral of the sphere's outward-oriented area form,
in the vertex order `a, b, c`. A common open hemisphere keeps the affine
simplex nonzero, giving this integral its spherical triangle interpretation. -/
def orientedAffineTriangleArea (a b c : Fin 3 → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, triangleSphereDensity a b c s t

private theorem triangleSphereDensity_integral {u a b c : Vec3}
    (ha : dNormSq a = 1) (hUa : 0 < u ⬝ᵥ a)
    (hUb : 0 < u ⬝ᵥ b) (hUc : 0 < u ⬝ᵥ c)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..1, triangleSphereDensity a b c s t) =
      triple a b c / (vnorm (affineSegment b c t) *
        (vnorm (affineSegment b c t) + a ⬝ᵥ affineSegment b c t)) := by
  let w := affineSegment b c t
  let k := a ⬝ᵥ w - 1
  let L := dNormSq (w - a)
  have hUw : 0 < u ⬝ᵥ w := affineSegment_in_hemisphere hUb hUc ht
  have hh (s : ℝ) : radialNorm k L s = vnorm (affineSegment a w s) := by
    unfold radialNorm vnorm k L
    rw [dNormSq_affineSegment ha]
  have hj (s : ℝ) : radialDot k s = a ⬝ᵥ affineSegment a w s := by
    have hunit : a ⬝ᵥ a = 1 := by
      simpa [dNormSq, dotProduct, Fin.sum_univ_three, sq] using ha
    rw [dot_affineSegment, hunit]
    unfold radialDot k
    ring
  have hq (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 < radialSq k L s := by
    apply Real.sqrt_pos.mp
    change 0 < radialNorm k L s
    rw [hh]
    exact norm_pos_of_hemisphere (affineSegment_in_hemisphere hUa hUw hs)
  have hn (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 < radialNorm k L s + radialDot k s := by
    rw [hh, hj]
    exact norm_plus_dot_pos ha hUa (affineSegment_in_hemisphere hUa hUw hs)
  calc
    _ = ∫ s in (0 : ℝ)..1, triple a b c * (s / radialNorm k L s ^ 3) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      change triangleSphereDensity a b c s t = triple a b c * (s / radialNorm k L s ^ 3)
      rw [triangleSphereDensity_eq hUa hUb hUc hs ht, hh]
      change s * triple a b c / vnorm (affineSegment a w s) ^ 3 =
        triple a b c * (s / vnorm (affineSegment a w s) ^ 3)
      ring
    _ = _ := by
      have hone : affineSegment a w 1 = w := by simp [affineSegment]
      rw [intervalIntegral.integral_const_mul, radialAreaIntegral hq hn, hh, hj, hone,
        ← mul_div_assoc, mul_one]

/-- Three unit vertices in one open hemisphere have oriented spherical triangle area
twice the principal argument of the Van Vleck number. -/
theorem orientedAffineTriangleArea_eq_two_vanVleck_arg {u a b c : Fin 3 → ℝ}
    (ha : dNormSq a = 1) (hb : dNormSq b = 1) (hc : dNormSq c = 1)
    (hUa : 0 < u ⬝ᵥ a) (hUb : 0 < u ⬝ᵥ b) (hUc : 0 < u ⬝ᵥ c) :
    orientedAffineTriangleArea a b c = 2 * (vanVleckNumber a b c).arg := by
  let α := a ⬝ᵥ b
  let β := a ⬝ᵥ c
  let γ := b ⬝ᵥ c
  let T := triple a b c
  have hUw (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      0 < u ⬝ᵥ affineSegment b c t := affineSegment_in_hemisphere hUb hUc ht
  have hq (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      0 < radialSq (γ - 1) (2 * (1 - γ)) t := by
    apply Real.sqrt_pos.mp
    change 0 < edgeNorm γ t
    rw [← unit_edge_norm hb hc]
    exact norm_pos_of_hemisphere (hUw t ht)
  have hA (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      0 < edgeNorm γ t + edgeDotA α β t := by
    rw [← unit_edge_norm hb hc, ← edge_dotA]
    exact norm_plus_dot_pos ha hUa (hUw t ht)
  have hB (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      0 < edgeNorm γ t + edgeDotB γ t := by
    rw [← unit_edge_norm hb hc, ← unit_edge_dotB hb]
    exact norm_plus_dot_pos hb hUb (hUw t ht)
  calc
    orientedAffineTriangleArea a b c =
        ∫ t in (0 : ℝ)..1, T / (edgeNorm γ t * (edgeNorm γ t + edgeDotA α β t)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      change (∫ s in (0 : ℝ)..1, triangleSphereDensity a b c s t) =
        T / (edgeNorm γ t * (edgeNorm γ t + edgeDotA α β t))
      rw [triangleSphereDensity_integral ha hUa hUb hUc ht, unit_edge_norm hb hc, edge_dotA]
    _ = 2 * (edgeValue α β γ T 1).arg :=
      edgeAreaIntegral (unit_gram ha hb hc) (unit_pair_dot_pos ha hb hUa hUb) hq hA hB
    _ = _ := by rw [unit_edge_terminal]

/-- For unit vertices in a common open hemisphere, the signed triangle area is
twice the principal phase of the ordered rank-one projector trace. -/
theorem orientedAffineTriangleArea_eq_two_projector_arg {u a b c : Fin 3 → ℝ}
    (ha : dNormSq a = 1) (hb : dNormSq b = 1) (hc : dNormSq c = 1)
    (hUa : 0 < u ⬝ᵥ a) (hUb : 0 < u ⬝ᵥ b) (hUc : 0 < u ⬝ᵥ c) :
    orientedAffineTriangleArea a b c =
      2 * (sphereProjector a * sphereProjector b * sphereProjector c).trace.arg := by
  rw [orientedAffineTriangleArea_eq_two_vanVleck_arg ha hb hc hUa hUb hUc,
    ← four_mul_trace_sphereProjector_triangle]
  exact congrArg (2 * ·) (Complex.arg_real_mul _ (by norm_num : (0 : ℝ) < 4))

end AreaFormula

end

end SKEFTHawking.TopologicalBand
