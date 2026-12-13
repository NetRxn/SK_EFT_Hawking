import SKEFTHawking.ADW.SimplicialResponse
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Bilinear source and the finite volume response

The fixed-link weight is an ordered product of two truncated exponentials.
The selection rules allow arbitrary cutoffs. At and above saturation,
commuting factors combine into the exponential of the total action.
The source and the two action grades are even.
The positive limit and nonvanishing partition functions are hypotheses.
The source interval without zeros must be common to all sufficiently large
volumes. Fixed-volume nonvanishing at zero does not establish this. The
diagonals here have equal odd endpoint degrees and odd source expansions.
The marked (3,1) and (7,1) numerators have even source expansions and are
outside this diagonal theorem. The family index imposes no growth in volume
or time extent. A physical application must supply those limits, a common
source convention and couplings, a matched dressing at fixed separation,
saturation of the cutoffs and the required nonvanishing. The derivative
bound is at an intermediate source which can depend on the patch and on
the chosen upper source. It does not bound the derivative at zero.
No regularity in volume, transfer positivity or existence of a gap is asserted.
-/

namespace SKEFTHawking.ADW.SimplicialSelection
open FiniteGrassmannCoframe FiniteGrassmannDiracBerezin FiniteGrassmannEvaluation
open Filter Set
open scoped Topology
noncomputable section

variable {L : Torus} {Q E B : Grassmann L}

/-- Above the source and action saturation thresholds the ordered weight
equals the nilpotent exponential of their sum, including at zero source. -/
theorem weight_eq_exp (hq : Q ∈ grade L 4) (he : E ∈ grade L 8)
    (hb : B ∈ grade L 2) (hc : Commute B (Q + E)) (h : ℝ)
    {cut n : ℕ} (ha : 2 * volume L ≤ cut) (hn : 4 * volume L ≤ n) :
    letI : Algebra ℚ (Grassmann L) := Algebra.restrictScalars ℚ ℂ (Grassmann L)
    nilExp n ((h : ℂ) • B) * nilExp cut (Q + E) =
      IsNilpotent.exp ((h : ℂ) • B + (Q + E)) := by
  letI : Algebra ℚ (Grassmann L) := Algebra.restrictScalars ℚ ℂ (Grassmann L)
  letI : IsScalarTower ℚ ℂ (Grassmann L) := IsScalarTower.restrictScalars ℚ ℂ (Grassmann L)
  have hs : ((h : ℂ) • B) ^ (n + 1) = 0 := by
    have hg := SetLike.pow_mem_graded (n+1) ((grade L 2).smul_mem (h : ℂ) hb)
    simp only [smul_eq_mul] at hg
    rw [grade_above_dimension L _ (by omega),Submodule.mem_bot] at hg
    exact hg
  have hw : (Q + E) ^ (cut + 1) = 0 := by
    simpa only [one_mul] using overfull hq he (cut+1)
      (SetLike.one_mem_graded (grade L)) (by omega)
  rw [nilExp_eq_exp _ _ hs,nilExp_eq_exp _ _ hw]
  exact (IsNilpotent.exp_add_of_commute (hc.smul_left (h : ℂ)) ⟨_,hs⟩ ⟨_,hw⟩).symm

open scoped IsMulCommutative in
theorem words_source_commute {ι κ : Type} [Fintype ι] [Fintype κ]
    (c : ι → ℂ) (a : ι → List (Leg L)) (t : κ → ℂ) (b : κ → List (Leg L))
    (x y : Site L) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    Commute (bilinear L x y M) (words c a + words t b) := by
  let s : bilinearAlgebra L := ⟨_, Subalgebra.add_mem _ (words_mem c a) (words_mem t b)⟩
  let m : bilinearAlgebra L := ⟨_, bilinear_mem L x y M⟩
  exact congrArg Subtype.val (mul_comm m s)

theorem odd_diagonal_even_source_zero (hq : Q ∈ grade L 4) (he : E ∈ grade L 8)
    {d : ℕ} (hd : Odd d) {x y : Grassmann L} (hx : x ∈ grade L d)
    (hy : y ∈ grade L d) (hb : B ∈ grade L 2) (cut : ℕ) {m : ℕ} (hm : Even m) :
    berezin L (x * y * B ^ m * nilExp cut (Q + E)) = 0 := by
  obtain ⟨k,rfl⟩ := hd
  obtain ⟨r,rfl⟩ := hm
  unfold nilExp
  rw [Finset.mul_sum,map_sum]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [mul_smul_comm,map_smul,forbidden_power hq he n
    (SetLike.mul_mem_graded (SetLike.mul_mem_graded hx hy) (SetLike.pow_mem_graded (r+r) hb))
      (by simp only [smul_eq_mul]; omega), smul_zero]

/-- Nonzero source-ordered limit requires a large source derivative at an
intermediate field in every sufficiently large volume. The order of limits
is volume first, positive field second, at fixed separation. -/
theorem response_cost (C : ℕ → ℝ → ℝ) (F : ℝ → ℝ) (a : ℝ)
    (ha : 0 < a) (h0 : ∀ n, C n 0 = 0)
    (hV : ∀ᶠ h in 𝓝[>] (0:ℝ), Tendsto (fun n ↦ C n h) atTop (𝓝 (F h)))
    (hF : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 a))
    (hreg : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      ContinuousOn (C n) (Icc 0 h) ∧ DifferentiableOn ℝ (C n) (Ioo 0 h)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, ∃ t ∈ Ioo 0 h,
      a / (2*h) < deriv (C n) t := by
  filter_upwards [hV,hreg,hF.eventually (lt_mem_nhds (show a/2 < a by linarith)),
    self_mem_nhdsWithin] with h hv hr ha' hh
  filter_upwards [hr, hv.eventually (lt_mem_nhds ha')] with n hn hC
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope (C n) hh hn.1 hn.2
  refine ⟨t,ht,?_⟩
  rw [he, h0,sub_zero,sub_zero,← div_div]
  exact div_lt_div_of_pos_right hC hh

def inserted (cut n : ℕ) (Q E B X : Grassmann L) (h : ℝ) : ℂ :=
  berezin L (X * nilExp n ((h:ℂ) • B) * nilExp cut (Q + E))

theorem inserted_sum (cut n : ℕ) (Q E B X : Grassmann L) (h : ℝ) :
    inserted cut n Q E B X h =
    ∑ k ∈ Finset.range (n+1), ((k.factorial : ℂ)⁻¹ * (h:ℂ)^k) •
      berezin L (X * B^k * nilExp cut (Q+E)) := by
  unfold inserted
  rw [show nilExp n ((h:ℂ) • B) = ∑ k ∈ Finset.range (n+1),
      (k.factorial : ℂ)⁻¹ • ((h:ℂ) • B)^k from rfl, Finset.mul_sum,Finset.sum_mul,map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_pow,smul_smul,mul_smul_comm,smul_mul_assoc,map_smul]

theorem inserted_partition_even (hq : Q ∈ grade L 4) (he : E ∈ grade L 8)
    (hb : B ∈ grade L 2) (cut n : ℕ) (h : ℝ) :
    inserted cut n Q E B 1 (-h) = inserted cut n Q E B 1 h := by
  rw [inserted_sum,inserted_sum,Complex.ofReal_neg]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases Nat.even_or_odd k with hk | hk
  · rw [hk.neg_pow]
  · rw [one_mul,odd_source_zero hq he hb hk,smul_zero,smul_zero]

theorem inserted_diagonal_odd (hq : Q ∈ grade L 4) (he : E ∈ grade L 8)
    {d : ℕ} (hd : Odd d) {x y : Grassmann L} (hx : x ∈ grade L d)
    (hy : y ∈ grade L d) (hb : B ∈ grade L 2) (cut n : ℕ) (h : ℝ) :
    inserted cut n Q E B (x*y) (-h) = -inserted cut n Q E B (x*y) h := by
  rw [inserted_sum,inserted_sum,Complex.ofReal_neg,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases Nat.even_or_odd k with hk | hk
  · rw [odd_diagonal_even_source_zero hq he hd hx hy hb _ hk,smul_zero,smul_zero,neg_zero]
  · rw [hk.neg_pow,mul_neg,neg_smul]

open MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω]

/-- Integrate the numerator and denominator in the same link measure.
The physical use of a ratio requires integrable weights and nonzero denominator. -/
def integrated (μ : Measure Ω) (q e b x : Ω → Grassmann L)
    (cut n : ℕ) (h : ℝ) : ℂ :=
  ∫ w, inserted cut n (q w) (e w) (b w) (x w) h ∂μ

def normalized (μ : Measure Ω) (q e b x y : Ω → Grassmann L)
    (cut n : ℕ) (h : ℝ) : ℂ :=
  integrated μ q e b (x*y) cut n h / integrated μ q e b 1 cut n h

theorem normalized_odd (μ : Measure Ω) (q e b x y : Ω → Grassmann L)
    (hq : ∀ w, q w ∈ grade L 4) (he : ∀ w, e w ∈ grade L 8)
    (hb : ∀ w, b w ∈ grade L 2) {d : ℕ} (hd : Odd d)
    (hx : ∀ w, x w ∈ grade L d) (hy : ∀ w, y w ∈ grade L d)
    (cut n : ℕ) (h : ℝ) :
    normalized μ q e b x y cut n (-h) = -normalized μ q e b x y cut n h := by
  unfold normalized integrated
  simp only [Pi.mul_apply, Pi.one_apply,
    inserted_diagonal_odd (hq _) (he _) hd (hx _) (hy _) (hb _),
    inserted_partition_even (hq _) (he _) (hb _),integral_neg,neg_div]

def coeff (q e b x : Ω → Grassmann L) (cut k : ℕ) (w : Ω) :=
  berezin L (x w * b w ^ k * nilExp cut (q w+e w))

theorem integral_expansion (μ : Measure Ω) (q e b x : Ω → Grassmann L) (cut n : ℕ)
    (hi : ∀ k ≤ n, Integrable (coeff q e b x cut k) μ) (h : ℝ) :
    integrated μ q e b x cut n h =
      ∑ k ∈ Finset.range (n+1), ((k.factorial : ℂ)⁻¹ * (h:ℂ)^k) •
        (∫ w, coeff q e b x cut k w ∂μ) := by
  simp only [integrated,inserted_sum,coeff]
  rw [integral_finsetSum]
  · simp_rw [integral_smul]
  · exact fun k hk ↦ (hi k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).smul
      ((k.factorial : ℂ)⁻¹ * (h:ℂ)^k)

theorem differentiable_integrated (μ : Measure Ω) (q e b x : Ω → Grassmann L) (cut n : ℕ)
    (hi : ∀ k ≤ n, Integrable (coeff q e b x cut k) μ) :
    Differentiable ℝ (integrated μ q e b x cut n) := by
  rw [funext (integral_expansion μ q e b x cut n hi)]
  simp only [smul_eq_mul]
  fun_prop

/-- A family can change the site and link spaces with volume. The probe pair
has a fixed odd degree within a patch. Positivity is not assumed. -/
structure Probe where
  labels : Torus
  links : Type
  measurable : MeasurableSpace links
  μ : @Measure links measurable
  q : links → Grassmann labels
  e : links → Grassmann labels
  b : links → Grassmann labels
  x : links → Grassmann labels
  y : links → Grassmann labels
  d : ℕ
  cut : ℕ
  n : ℕ
  hq : ∀ w, q w ∈ grade labels 4
  he : ∀ w, e w ∈ grade labels 8
  hb : ∀ w, b w ∈ grade labels 2
  hd : Odd d
  hx : ∀ w, x w ∈ grade labels d
  hy : ∀ w, y w ∈ grade labels d
  intZ : ∀ k ≤ n, Integrable (coeff q e b 1 cut k) μ
  intN : ∀ k ≤ n, Integrable (coeff q e b (x*y) cut k) μ

attribute [local instance] Probe.measurable

namespace Probe
variable (p : Probe)

def Z := integrated p.μ p.q p.e p.b 1 p.cut p.n

def signal (h : ℝ) : ℝ := (normalized p.μ p.q p.e p.b p.x p.y p.cut p.n h).re

/-- Exact same measure and insertion for source and action. The insertion does
not move past either exponential. As elsewhere, the integral is the totalized
Bochner integral, and finite-volume applications must check integrability. -/
theorem integrated_exp (X : p.links → Grassmann p.labels)
    (hc : ∀ w, Commute (p.b w) (p.q w + p.e w)) (h : ℝ)
    (ha : 2 * volume p.labels ≤ p.cut) (hn : 4 * volume p.labels ≤ p.n) :
    letI : Algebra ℚ (Grassmann p.labels) := Algebra.restrictScalars ℚ ℂ (Grassmann p.labels)
    integrated p.μ p.q p.e p.b X p.cut p.n h =
      ∫ w, berezin p.labels (X w * IsNilpotent.exp
        ((h : ℂ) • p.b w + (p.q w + p.e w))) ∂p.μ := by
  letI : Algebra ℚ (Grassmann p.labels) := Algebra.restrictScalars ℚ ℂ (Grassmann p.labels)
  apply integral_congr_ae
  filter_upwards with w
  rw [inserted,mul_assoc,weight_eq_exp (p.hq w) (p.he w) (p.hb w) (hc w) h ha hn]

theorem signal_zero : p.signal 0 = 0 := by
  have h := congrArg Complex.re (normalized_odd p.μ p.q p.e p.b p.x p.y
    p.hq p.he p.hb p.hd p.hx p.hy p.cut p.n 0)
  rw [neg_zero,Complex.neg_re] at h
  unfold signal
  linarith

theorem signal_regular {h : ℝ} (hz : p.Z h ≠ 0) : DifferentiableAt ℝ p.signal h := by
  have hn := differentiable_integrated p.μ p.q p.e p.b (p.x*p.y) p.cut p.n p.intN
  have hd := differentiable_integrated p.μ p.q p.e p.b 1 p.cut p.n p.intZ
  exact Complex.reCLM.differentiableAt.comp h ((hn h).div (hd h) hz)

def zCoeff (k : ℕ) : ℂ := (k.factorial : ℂ)⁻¹ *
  (∫ w, coeff p.q p.e p.b 1 p.cut k w ∂p.μ)

theorem Z_sum (t : ℝ) :
    p.Z t = ∑ k ∈ Finset.range (p.n + 1), p.zCoeff k * (t:ℂ)^k := by
  rw [Z,integral_expansion _ _ _ _ _ _ _ p.intZ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [zCoeff,smul_eq_mul,mul_right_comm]

theorem odd_zCoeff {k : ℕ} (hk : Odd k) : p.zCoeff k = 0 := by
  have h : coeff p.q p.e p.b 1 p.cut k = 0 := by
    funext w
    rw [coeff, Pi.one_apply,one_mul,odd_source_zero (p.hq w) (p.he w) (p.hb w) hk]
    rfl
  simp [zCoeff,h]

def numCoeff (k : ℕ) : ℂ := (k.factorial : ℂ)⁻¹ *
  (∫ w, coeff p.q p.e p.b (p.x * p.y) p.cut k w ∂p.μ)

theorem even_numCoeff {k : ℕ} (hk : Even k) : p.numCoeff k = 0 := by
  have h : coeff p.q p.e p.b (p.x * p.y) p.cut k = 0 := by
    funext w
    rw [coeff,Pi.mul_apply,odd_diagonal_even_source_zero
      (p.hq w) (p.he w) p.hd (p.hx w) (p.hy w) (p.hb w) _ hk]
    rfl
  simp [numCoeff,h]

/-- A lower bound for the absolute partition function on the interval. -/
def partitionMargin (δ : ℝ) : ℝ := ‖p.zCoeff 0‖ -
  ∑ k ∈ (Finset.range (p.n+1)).erase 0, ‖p.zCoeff k‖ * δ^k

/-- A single known source coefficient limits the size of the margin. The
inequality is only a test of this sufficient criterion for nonvanishing. -/
theorem margin_upper {δ : ℝ} (hδ : 0 ≤ δ) {k : ℕ} (hk : k ≠ 0) (hn : k ≤ p.n) :
    p.partitionMargin δ ≤ ‖p.zCoeff 0‖ - ‖p.zCoeff k‖ * δ^k := by
  apply sub_le_sub_left
  exact Finset.single_le_sum (f := fun i ↦ ‖p.zCoeff i‖ * δ^i)
    (fun i _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hδ _))
    (Finset.mem_erase.mpr ⟨hk, Finset.mem_range.mpr (Nat.lt_succ_of_le hn)⟩)

/-- Coefficient bound for the numerator divided by positive source strength. -/
def numeratorEnvelope (δ : ℝ) : ℝ :=
  ∑ k ∈ (Finset.range (p.n+1)).erase 0, ‖p.numCoeff k‖ * δ^(k-1)

theorem margin_le {δ t : ℝ} (ht : t ∈ Icc 0 δ) : p.partitionMargin δ ≤ ‖p.Z t‖ := by
  classical
  have hs := p.Z_sum t
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos p.n) :
    0 ∈ Finset.range (p.n+1)),pow_zero,mul_one] at hs
  unfold partitionMargin
  rw [hs]
  apply le_trans _ (norm_sub_le_norm_add _ _)
  apply sub_le_sub_left
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 _) (norm_nonneg _)

/-- A sufficient nonvanishing test. The odd coefficients vanish identically. -/
theorem zero_free {δ : ℝ}
    (bound : ∑ k ∈ (Finset.range (p.n+1)).erase 0, ‖p.zCoeff k‖ * δ^k < ‖p.zCoeff 0‖)
    {t : ℝ} (ht : t ∈ Icc 0 δ) : p.Z t ≠ 0 := by
  have hp : 0 < p.partitionMargin δ := sub_pos.mpr bound
  exact norm_pos_iff.mp (hp.trans_le (p.margin_le ht))

theorem signal_bound {δ t : ℝ} (ht : t ∈ Icc 0 δ) (hp : 0 < p.partitionMargin δ) :
    |p.signal t| * p.partitionMargin δ ≤ t * p.numeratorEnvelope δ := by
  have hz := hp.trans_le (p.margin_le ht)
  let N := integrated p.μ p.q p.e p.b (p.x*p.y) p.cut p.n t
  have hn : N = ∑ k ∈ Finset.range (p.n+1), p.numCoeff k * (t:ℂ)^k := by
    unfold N
    rw [integral_expansion _ _ _ _ _ _ _ p.intN]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [numCoeff,smul_eq_mul,mul_right_comm]
  calc
    _ ≤ ‖N / p.Z t‖ * ‖p.Z t‖ :=
      mul_le_mul (Complex.abs_re_le_norm _) (p.margin_le ht) hp.le (norm_nonneg _)
    _ = ‖N‖ := by rw [norm_div,div_mul_cancel₀ _ hz.ne']
    _ ≤ _ := by
      rw [hn,← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos p.n) :
        0 ∈ Finset.range (p.n+1)),p.even_numCoeff (show Even 0 from ⟨0,rfl⟩),zero_mul,zero_add,
        numeratorEnvelope,Finset.mul_sum]
      apply (norm_sum_le _ _).trans
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hne := (Finset.mem_erase.mp hk).1
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1,
        show t ^ k = t * t ^ (k-1) by rw [← pow_succ',Nat.sub_add_cancel (by omega)],mul_left_comm]
      gcongr
      all_goals first | exact ht.1 | exact ht.2

end Probe

theorem probe_cost (P : ℕ → Probe) (F : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (hV : ∀ᶠ h in 𝓝[>] (0:ℝ), Tendsto (fun n ↦ (P n).signal h) atTop (𝓝 (F h)))
    (hF : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 a))
    {δ : ℝ} (hδ : 0 < δ)
    (hZ : ∀ᶠ n in atTop, ∀ t ∈ Icc 0 δ, (P n).Z t ≠ 0) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, ∃ t ∈ Ioo 0 h,
      a / (2*h) < deriv (P n).signal t := by
  refine response_cost (fun n ↦ (P n).signal) F a ha (fun n ↦ (P n).signal_zero) hV hF ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with h hh
  filter_upwards [hZ] with n hn
  have hd : DifferentiableOn ℝ (P n).signal (Icc 0 h) :=
    fun t ht ↦ ((P n).signal_regular (hn t ⟨ht.1,ht.2.trans hh.le⟩)).differentiableWithinAt
  exact ⟨hd.continuousOn,hd.mono Ioo_subset_Icc_self⟩

/-- A positive limiting signal forces arbitrarily large coefficient ratios
unless the common denominator margin fails. The volume threshold can depend
on the chosen source. No differentiability or exchange of limits is used. -/
theorem unbounded_ratio (P : ℕ → Probe) (F : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (hV : ∀ᶠ h in 𝓝[>] (0:ℝ), Tendsto (fun n ↦ (P n).signal h) atTop (𝓝 (F h)))
    (hF : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 a))
    {δ : ℝ} (hδ : 0 < δ) (hm : ∀ᶠ n in atTop, 0 < (P n).partitionMargin δ) :
    Tendsto (fun n ↦ (P n).numeratorEnvelope δ / (P n).partitionMargin δ) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  have hb : ∀ᶠ t in 𝓝[>] (0:ℝ), t * M < a / 2 := by
    have h : Continuous (fun t : ℝ ↦ t * M) := by fun_prop
    exact (h.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
      (gt_mem_nhds (show 0 * M < a / 2 by linarith))
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t * M < a / 2 ∧ t < δ ∧
      Tendsto (fun n ↦ (P n).signal t) atTop (𝓝 (F t)) ∧ a / 2 < F t := by
    filter_upwards [self_mem_nhdsWithin,hb,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ),
      hV,hF.eventually (lt_mem_nhds (show a / 2 < a by linarith))]
      with t ht hM hd hv hf using ⟨ht,hM,hd,hv,hf⟩
  obtain ⟨t,ht,hmt,htδ,htV,htF⟩ := he.exists
  have ht0 : 0 < t := ht
  filter_upwards [hm,htV.eventually (lt_mem_nhds htF)] with n hn hsig
  have h := (P n).signal_bound (δ := δ) (t := t) ⟨ht0.le,htδ.le⟩ hn
  apply (le_div_iff₀ hn).mpr
  apply le_of_mul_le_mul_left _ ht0
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right
    ((hmt.trans hsig).le.trans (le_abs_self _)) hn.le).trans h

end
end SKEFTHawking.ADW.SimplicialSelection
