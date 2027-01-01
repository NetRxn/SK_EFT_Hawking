import SKEFTHawking.QuantumNetwork.GibbsVariational
import SKEFTHawking.QuantumNetwork.SharpFannesAudenaert
import SKEFTHawking.QuantumNetwork.FidelityBounds
import Mathlib.Algebra.BigOperators.Module

/-!
# The exact range of the entropy in a trace-distance ball around a given state

Let `σ` be a density operator with eigenvalues `s₁ ≥ … ≥ s_d`, and let `δ` be a trace distance, with
the normalisation `traceDist ρ σ = ½ ‖ρ - σ‖₁` of the library. This file finds the largest and the
smallest von Neumann entropy of a density operator `ρ` with `traceDist ρ σ ≤ δ`.

* Largest entropy. Cut the eigenvalues at a level `a` and fill them up to a level `b ≤ a`, with
  `∑ (sᵢ - a)₊ = ∑ (b - sᵢ)₊ = δ`. Such levels exist when `δ` is at most the distance from `σ` to
  the maximally mixed state (`exists_flatten_levels`). The largest entropy is then that of the
  flattened spectrum (`isGreatest_ballEntropies_flattened`). If the maximally mixed state is within
  `δ`, the largest entropy is `log d` (`isGreatest_ballEntropies_log_card`).
* Smallest entropy. Replace each partial sum `s₁ + … + s_k` with `k ≥ 1` by
  `min 1 (s₁ + … + s_k + δ)`. This adds `δ` to the largest eigenvalue and takes it from the smallest
  ones. The smallest entropy is that of the sharpened spectrum (`isLeast_ballEntropies_sharpened`).

The lower end is an explicit function of the spectrum of `σ` and of `δ`. The upper end is explicit
up to the two levels `a` and `b`, which are only shown to exist. `isGreatest_ballEntropies_qubit` is a
numerical case: `σ = diag(9/10, 1/10)` and `δ = 1/20` give the levels `17/20` and `3/20`.

The certificate form `entropy_le_cross_add_spread` holds for any full-rank reference state `ω` and
does not need the levels. The ends lie inside the sharp Fannes-Audenaert window of the library
(`flattened_le_fannes_window`, `log_card_le_fannes_window`, `fannes_window_le_sharpened`).

The results are known: E. P. Hanson and N. Datta, "Maximum and minimum entropy states yielding local
continuity bounds", J. Math. Phys. 59, 042204 (2018), arXiv:1706.02212. The proof of the
upper end by the inequality
`log x ≤ x - 1` and of the lower end by summation by parts is written out here.
-/

namespace SKEFTHawking.QuantumNetwork

open Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## 1. The certificate form, for any full-rank reference -/

/-- The functional calculus of a constant function is a multiple of the identity. -/
private theorem cfc_const_eq {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (c : ℝ) :
    hM.cfc (fun _ => c) = (c : ℂ) • (1 : Matrix ι ι ℂ) := by
  have h : diagonal (RCLike.ofReal ∘ (fun _ => c) ∘ hM.eigenvalues : ι → ℂ)
      = (c : ℂ) • (1 : Matrix ι ι ℂ) := by
    rw [smul_one_eq_diagonal]; rfl
  rw [Matrix.IsHermitian.cfc, h, map_smul, map_one]

/-- **A traceless change of state changes an expectation by at most half its trace norm times the
spread.** If `f` maps the eigenvalues of the Hermitian operator `ω` into `[lo, hi]`, then
`Re tr (D f(ω)) ≤ ½ ‖D‖₁ (hi - lo)` for every traceless Hermitian `D`. -/
private theorem re_trace_mul_cfc_le {D ω : Matrix ι ι ℂ} (hD : D.IsHermitian) (hD0 : D.trace = 0)
    (hω : ω.IsHermitian) {f : ℝ → ℝ} {lo hi : ℝ} (hlo : ∀ i, lo ≤ f (hω.eigenvalues i))
    (hhi : ∀ i, f (hω.eigenvalues i) ≤ hi) :
    (D * hω.cfc f).trace.re ≤ (1 / 2) * traceNorm D * (hi - lo) := by
  have tr_c : ∀ (A : Matrix ι ι ℂ) (c : ℝ),
      (A * hω.cfc (fun _ => c)).trace.re = c * A.trace.re := by
    intro A c
    rw [cfc_const_eq, mul_smul_comm, mul_one, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have h1 := (Complex.le_def.1 (trace_mul_nonneg (negPart_posSemidef hD)
    (cfc_posSemidef hω (f := fun x => f x - lo) fun i => sub_nonneg.2 (hlo i)))).1
  have h2 := (Complex.le_def.1 (trace_mul_nonneg (posPart_posSemidef hD)
    (cfc_posSemidef hω (f := fun x => hi - f x) fun i => sub_nonneg.2 (hhi i)))).1
  rw [← cfc_sub, Matrix.mul_sub, trace_sub, Complex.sub_re, tr_c] at h1 h2
  have h3 : (D * hω.cfc f).trace.re
      = (posPart hD * hω.cfc f).trace.re - (negPart hD * hω.cfc f).trace.re := by
    conv_lhs => rw [self_eq_posPart_sub_negPart hD]
    rw [Matrix.sub_mul, trace_sub, Complex.sub_re]
  have h4 : (posPart hD).trace.re - (negPart hD).trace.re = 0 := by
    rw [← Complex.sub_re, ← trace_sub, ← self_eq_posPart_sub_negPart hD, hD0, Complex.zero_re]
  have h5 : traceNorm D = 2 * (posPart hD).trace.re := by
    rw [traceNorm_hermitian_eq hD, eigPosSum_eq_re_trace_posPart, hD0, Complex.zero_re, sub_zero]
  rw [h3, h5]
  simp only [Complex.zero_re] at h1 h2
  have h6 : (negPart hD).trace.re = (posPart hD).trace.re := by linarith
  rw [h6] at h1
  linarith

/-- **Entropy certificate with any full-rank reference.** Let `ω` be a density operator whose
eigenvalues lie in `[m, M]` with `m > 0`. Every density operator `ρ` within trace distance `δ` of
`σ` has `S(ρ) ≤ -tr (σ log ω) + δ log (M / m)`. With `m`, `M` the extreme eigenvalues this is the
bound with the spread `log (λmax ω / λmin ω)`. -/
theorem entropy_le_cross_add_spread {ρ σ ω : Matrix ι ι ℂ} (hρ : IsDensityOperator ρ)
    (hσ : IsDensityOperator σ) (hω : ω.PosDef) (hωtr : ω.trace = 1) {δ m M : ℝ}
    (hδ : traceDist ρ σ ≤ δ) (hm : 0 < m) (hlo : ∀ i, m ≤ hω.1.eigenvalues i)
    (hhi : ∀ i, hω.1.eigenvalues i ≤ M) :
    vonNeumannEntropy hρ.1.isHermitian
      ≤ -(σ * matrixLog hω.1).trace.re + δ * Real.log (M / m) := by
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hρ.2
    simp [Matrix.trace] at this
  obtain ⟨i₀⟩ := hne
  have hmM : m ≤ M := (hlo i₀).trans (hhi i₀)
  have hM : 0 < M := hm.trans_le hmM
  have h1 := vonNeumannEntropy_le_cross hρ hω hωtr
  have h2 := re_trace_mul_cfc_le (D := σ - ρ) (hσ.1.isHermitian.sub hρ.1.isHermitian)
    (by rw [trace_sub, hσ.2, hρ.2, sub_self]) hω.1 (f := Real.log) (lo := Real.log m)
    (hi := Real.log M) (fun i => Real.log_le_log hm (hlo i))
    (fun i => Real.log_le_log (hm.trans_le (hlo i)) (hhi i))
  have h3 : (1 / 2) * traceNorm (σ - ρ) = traceDist ρ σ := (traceDist_comm σ ρ)
  have h4 : 0 ≤ Real.log M - Real.log m := sub_nonneg.2 (Real.log_le_log hm hmM)
  rw [h3, Matrix.sub_mul, trace_sub, Complex.sub_re] at h2
  rw [Real.log_div hM.ne' hm.ne']
  have h5 := mul_le_mul_of_nonneg_right hδ h4
  have h6 : matrixLog hω.1 = hω.1.cfc Real.log := rfl
  rw [h6] at h1 ⊢
  linarith

/-! ## 2. The two inequalities for spectra -/

/-- `-r log r ≤ -r log w + w - r` for `r ≥ 0` and `w > 0`. -/
private theorem negMulLog_le_tangent {r w : ℝ} (hr : 0 ≤ r) (hw : 0 < w) :
    Real.negMulLog r ≤ -r * Real.log w + (w - r) := by
  rcases hr.eq_or_lt with h | h
  · rw [← h]; simp [hw.le]
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hw h)
    rw [Real.log_div hw.ne' h.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 h.le
    have h3 : r * (w / r - 1) = w - r := by field_simp
    rw [h3] at h2
    rw [Real.negMulLog]; linarith

/-- The upper end for spectra: a probability vector `r` within total variation `δ` of `s` has at
most the entropy of `s` flattened between the levels `b ≤ a`. -/
private theorem entropy_le_clamp {κ : Type*} [Fintype κ] {r s : κ → ℝ} {δ a b : ℝ}
    (hr0 : ∀ i, 0 ≤ r i) (hrs : ∑ i, r i = ∑ i, s i) (hd : ∑ i, |r i - s i| ≤ 2 * δ) (hb : 0 < b)
    (hab : b ≤ a) (h1 : ∑ i, max (s i - a) 0 = δ) (h2 : ∑ i, max (b - s i) 0 = δ) :
    ∑ i, Real.negMulLog (r i) ≤ ∑ i, Real.negMulLog (min a (max b (s i))) := by
  have hll : Real.log b ≤ Real.log a := Real.log_le_log hb hab
  set c := (Real.log a + Real.log b) / 2 with hc
  have key : ∀ i, Real.negMulLog (r i) ≤ Real.negMulLog (min a (max b (s i)))
      - max (s i - a) 0 * Real.log a + max (b - s i) 0 * Real.log b
      + |r i - s i| * ((Real.log a - Real.log b) / 2) + (s i - r i) * c
      + (s i - max (s i - a) 0 + max (b - s i) 0 - r i) := by
    intro i
    set w := min a (max b (s i)) with hw
    have hwb : b ≤ w := le_min hab (le_max_left _ _)
    have hwa : w ≤ a := min_le_left _ _
    have hw0 : 0 < w := hb.trans_le hwb
    have hws : w = s i - max (s i - a) 0 + max (b - s i) 0 := by
      rcases le_total (s i) b with h | h
      · rw [hw, max_eq_left h, min_eq_right hab, max_eq_right (by linarith),
          max_eq_left (by linarith)]; ring
      · rcases le_total (s i) a with h' | h'
        · rw [hw, max_eq_right h, min_eq_right h', max_eq_right (by linarith),
            max_eq_right (by linarith)]; ring
        · rw [hw, max_eq_right h, min_eq_left h', max_eq_left (by linarith),
            max_eq_right (by linarith)]; ring
    have hlog : (w - s i) * Real.log w
        = -(max (s i - a) 0 * Real.log a) + max (b - s i) 0 * Real.log b := by
      rcases le_total (s i) b with h | h
      · have : w = b := by rw [hw, max_eq_left h, min_eq_right hab]
        rw [this, max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rcases le_total (s i) a with h' | h'
        · have : w = s i := by rw [hw, max_eq_right h, min_eq_right h']
          rw [this, max_eq_right (by linarith), max_eq_right (by linarith)]; ring
        · have : w = a := by rw [hw, max_eq_right h, min_eq_left h']
          rw [this, max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    have h3 := negMulLog_le_tangent (hr0 i) hw0
    have h4 : (s i - r i) * (Real.log w - c)
        ≤ |r i - s i| * ((Real.log a - Real.log b) / 2) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_sub_comm (s i)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h5 := Real.log_le_log hb hwb
      have h6 := Real.log_le_log hw0 hwa
      rw [abs_le]; constructor <;> linarith
    have h7 : Real.negMulLog w = -w * Real.log w := rfl
    rw [← hws, h7]
    nlinarith [h3, h4, hlog]
  refine (Finset.sum_le_sum fun i _ => key i).trans ?_
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, h2, hrs]
  have h8 := mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ (Real.log a - Real.log b) / 2)
  linarith

/-- **Karamata's inequality for the entropy.** If `r` is nonincreasing, `r` and `t` are nonnegative
with the same total over `i < N`, and every partial sum of `r` is at most that of `t`, then `t` has
at most the entropy of `r`. The vector `t` need not be sorted. -/
theorem sum_negMulLog_le_of_partialSum_le {N : ℕ} {r t : ℕ → ℝ} (hr : Antitone r)
    (hr0 : ∀ i, 0 ≤ r i) (ht0 : ∀ i, 0 ≤ t i)
    (hpart : ∀ k ≤ N, ∑ i ∈ Finset.range k, r i ≤ ∑ i ∈ Finset.range k, t i)
    (htot : ∑ i ∈ Finset.range N, r i = ∑ i ∈ Finset.range N, t i) :
    ∑ i ∈ Finset.range N, Real.negMulLog (t i) ≤ ∑ i ∈ Finset.range N, Real.negMulLog (r i) := by
  -- a positive lower bound for the positive entries of `r`
  obtain ⟨e, he0, he⟩ : ∃ e > 0, ∀ i < N, 0 < r i → e ≤ r i := by
    by_cases hS : ((Finset.range N).filter fun i => 0 < r i).Nonempty
    · obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image _ r hS
      refine ⟨r j, (Finset.mem_filter.1 hj).2, fun i hi hpos => hmin i ?_⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hpos⟩
    · refine ⟨1, one_pos, fun i hi hpos => absurd ?_ hS⟩
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hpos⟩⟩
  -- where `r` vanishes, `t` vanishes
  have hzero : ∀ i < N, r i = 0 → t i = 0 := by
    intro i hi h0
    have h1 : ∑ j ∈ Finset.Ico i N, r j = 0 := by
      refine Finset.sum_eq_zero fun j hj => le_antisymm ?_ (hr0 j)
      exact h0 ▸ hr (Finset.mem_Ico.1 hj).1
    have h2 := Finset.sum_range_add_sum_Ico r hi.le
    have h3 := Finset.sum_range_add_sum_Ico t hi.le
    have h4 := hpart i hi.le
    have h5 : t i ≤ ∑ j ∈ Finset.Ico i N, t j :=
      Finset.single_le_sum (fun j _ => ht0 j) (Finset.mem_Ico.2 ⟨le_rfl, hi⟩)
    exact le_antisymm (by linarith) (ht0 i)
  set c : ℕ → ℝ := fun i => -Real.log (max (r i) e) with hc
  have hcmono : Monotone c := fun i j hij => neg_le_neg
    (Real.log_le_log (lt_max_of_lt_right he0) (max_le_max (hr hij) le_rfl))
  have key : ∀ i ∈ Finset.range N, Real.negMulLog (t i)
      ≤ Real.negMulLog (r i) + c i * (t i - r i) + (r i - t i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rcases (hr0 i).eq_or_lt with h | h
    · rw [hzero i hi h.symm, ← h]; simp
    · have h1 := negMulLog_le_tangent (ht0 i) h
      have h2 : c i = -Real.log (r i) := by simp only [hc]; rw [max_eq_left (he i hi h)]
      have h3 : Real.negMulLog (r i) = -r i * Real.log (r i) := rfl
      rw [h2, h3]; linarith
  have habel : ∑ i ∈ Finset.range N, c i * (t i - r i) ≤ 0 := by
    have h1 := Finset.sum_range_by_parts c (fun i => t i - r i) N
    simp only [smul_eq_mul, Finset.sum_sub_distrib] at h1
    simp only [mul_sub, Finset.sum_sub_distrib] at h1 ⊢
    rw [h1, htot, sub_self]
    have h2 : 0 ≤ ∑ i ∈ Finset.range (N - 1), (c (i + 1) - c i)
        * (∑ j ∈ Finset.range (i + 1), t j - ∑ j ∈ Finset.range (i + 1), r j) := by
      refine Finset.sum_nonneg fun i hi => mul_nonneg (sub_nonneg.2 (hcmono (Nat.le_succ i))) ?_
      have := Finset.mem_range.1 hi
      exact sub_nonneg.2 (hpart (i + 1) (by omega))
    simp only [mul_sub, Finset.sum_sub_distrib] at h2
    linarith
  refine (Finset.sum_le_sum key).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, htot]
  linarith

/-! ## 3. The sharpened spectrum -/

/-- Partial sums of the sharpened spectrum: `min 1 (s 0 + … + s (k - 1) + δ)` for `k ≥ 1`. -/
noncomputable def sharpenSum (s : ℕ → ℝ) (δ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else min 1 (∑ i ∈ Finset.range k, s i + δ)

/-- The sharpened spectrum: `δ` is added to the first entry and taken from the last ones. -/
noncomputable def sharpen (s : ℕ → ℝ) (δ : ℝ) (k : ℕ) : ℝ :=
  sharpenSum s δ (k + 1) - sharpenSum s δ k

/-- The partial sums of `sharpen` are `sharpenSum`. -/
theorem sum_sharpen (s : ℕ → ℝ) (δ : ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range k, sharpen s δ i = sharpenSum s δ k := by
  simp only [sharpen]
  have h0 : sharpenSum s δ 0 = 0 := by simp [sharpenSum]
  rw [Finset.sum_range_sub, h0, sub_zero]

/-- The sharpened spectrum is nonnegative. -/
theorem sharpen_nonneg {s : ℕ → ℝ} {δ : ℝ} (hs : ∀ i, 0 ≤ s i) (hδ : 0 ≤ δ) (k : ℕ) :
    0 ≤ sharpen s δ k := by
  rw [sharpen, sharpenSum, sharpenSum, ite_eq_right (Nat.succ_ne_zero k), sub_nonneg]
  by_cases hk : k = 0
  · rw [ite_eq_left hk]
    exact le_min zero_le_one (add_nonneg (Finset.sum_nonneg fun i _ => hs i) hδ)
  · rw [ite_eq_right hk, Finset.sum_range_succ]
    exact min_le_min le_rfl (by linarith [hs k])

/-- Sharpening keeps the total equal to one. -/
theorem sharpenSum_total {s : ℕ → ℝ} {δ : ℝ} {N : ℕ} (hδ : 0 ≤ δ)
    (h1 : ∑ i ∈ Finset.range N, s i = 1) : sharpenSum s δ N = 1 := by
  have hN : N ≠ 0 := by rintro rfl; simp at h1
  rw [sharpenSum, ite_eq_right hN, h1, min_eq_left (by linarith)]

/-- The sharpened spectrum is within total variation `δ` of the original one. -/
theorem sum_abs_sharpen_sub_le {s : ℕ → ℝ} {δ : ℝ} {N : ℕ} (hs : ∀ i, 0 ≤ s i) (hδ : 0 ≤ δ)
    (h1 : ∑ i ∈ Finset.range N, s i = 1) :
    ∑ i ∈ Finset.range N, |sharpen s δ i - s i| ≤ 2 * δ := by
  have hN : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; simp at h1)
  have hs0 : s 0 ≤ 1 := h1 ▸ Finset.single_le_sum (fun i _ => hs i) (Finset.mem_range.2 hN)
  have e0 : sharpen s δ 0 = min 1 (s 0 + δ) := by simp [sharpen, sharpenSum]
  have h0 : 0 ≤ sharpen s δ 0 - s 0 := by
    rw [e0, sub_nonneg]; exact le_min hs0 (by linarith)
  have h0' : sharpen s δ 0 - s 0 ≤ δ := by
    rw [e0]; linarith [min_le_right 1 (s 0 + δ)]
  have hk : ∀ k, k ≠ 0 → sharpen s δ k - s k ≤ 0 := by
    intro k hk
    rw [sharpen, sharpenSum, sharpenSum, ite_eq_right (Nat.succ_ne_zero k), ite_eq_right hk,
      Finset.sum_range_succ]
    have := hs k
    rcases le_total 1 (∑ i ∈ Finset.range k, s i + δ) with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]; linarith
    · rw [min_eq_right h]
      linarith [min_le_right 1 (∑ i ∈ Finset.range k, s i + s k + δ)]
  have key : ∀ i ∈ Finset.range N, |sharpen s δ i - s i|
      = (if i = 0 then 2 * (sharpen s δ 0 - s 0) else 0) - (sharpen s δ i - s i) := by
    intro i _
    by_cases hi : i = 0
    · subst hi; rw [ite_eq_left rfl, abs_of_nonneg h0]; ring
    · rw [ite_eq_right hi, abs_of_nonpos (hk i hi)]; ring
  rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_sharpen,
    sharpenSum_total hδ h1, h1, Finset.sum_ite_eq' , ite_eq_left (Finset.mem_range.2 hN)]
  linarith

/-! ## 4. States with a prescribed spectrum in the eigenbasis of `σ` -/

/-- The operator with the eigenvectors of `σ` and the eigenvalues `w`. -/
noncomputable def withSpectrum {σ : Matrix ι ι ℂ} (hσ : σ.IsHermitian) (w : ι → ℝ) :
    Matrix ι ι ℂ :=
  Unitary.conjStarAlgAut ℂ _ hσ.eigenvectorUnitary (diagonal (RCLike.ofReal ∘ w))

/-- With its own eigenvalues the construction gives back `σ`. -/
theorem withSpectrum_eigenvalues {σ : Matrix ι ι ℂ} (hσ : σ.IsHermitian) :
    withSpectrum hσ hσ.eigenvalues = σ := hσ.spectral_theorem.symm

/-- Real eigenvalues give a Hermitian operator. -/
theorem withSpectrum_isHermitian {σ : Matrix ι ι ℂ} (hσ : σ.IsHermitian) (w : ι → ℝ) :
    (withSpectrum hσ w).IsHermitian := by
  rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, withSpectrum, ← map_star,
    Matrix.star_eq_conjTranspose, diagonal_conjTranspose]
  congr 2

/-- A sum over the eigenvalues of `withSpectrum hσ w` is the sum over `w`. -/
theorem sum_eigenvalues_withSpectrum {σ : Matrix ι ι ℂ} (hσ : σ.IsHermitian) (w : ι → ℝ)
    (h : (withSpectrum hσ w).IsHermitian) (f : ℝ → ℝ) :
    ∑ i, f (h.eigenvalues i) = ∑ i, f (w i) := by
  have hms : Multiset.map h.eigenvalues Finset.univ.val = Multiset.map w Finset.univ.val := by
    have hofReal : Function.Injective (RCLike.ofReal : ℝ → ℂ) := Complex.ofReal_injective
    apply Multiset.map_injective hofReal
    have hch : (withSpectrum hσ w).charpoly
        = (diagonal (RCLike.ofReal ∘ w : ι → ℂ)).charpoly := by
      rw [withSpectrum, Unitary.conjStarAlgAut_apply, mul_assoc, Matrix.charpoly_mul_comm,
        mul_assoc, Unitary.coe_star_mul_self, mul_one]
    rw [Multiset.map_map, Multiset.map_map, ← h.roots_charpoly_eq_eigenvalues, hch,
      charpoly_diagonal, Finset.prod_eq_multiset_prod]
    rw [show (fun i => Polynomial.X - Polynomial.C ((RCLike.ofReal ∘ w : ι → ℂ) i))
          = (fun a => Polynomial.X - Polynomial.C a) ∘ (RCLike.ofReal ∘ w : ι → ℂ) from rfl,
      ← Multiset.map_map, Polynomial.roots_multiset_prod_X_sub_C]
  have h2 := congrArg (fun s => (Multiset.map f s).sum) hms
  simpa only [Multiset.map_map, Finset.sum_eq_multiset_sum, Function.comp_def] using h2

/-- A probability vector of eigenvalues gives a density operator. -/
theorem withSpectrum_isDensityOperator {σ : Matrix ι ι ℂ} (hσ : σ.IsHermitian) {w : ι → ℝ}
    (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) : IsDensityOperator (withSpectrum hσ w) := by
  constructor
  · rw [withSpectrum, Unitary.conjStarAlgAut_apply]
    have hd : (diagonal (RCLike.ofReal ∘ w : ι → ℂ)).PosSemidef := by
      refine Matrix.PosSemidef.diagonal fun i => ?_
      simp only [Pi.zero_apply, Function.comp_apply]
      exact Complex.zero_le_real.mpr (h0 i)
    have h := hd.conjTranspose_mul_mul_same ((hσ.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ)
    simpa [Matrix.conjTranspose_conjTranspose, ← Matrix.star_eq_conjTranspose, mul_assoc] using h
  · rw [withSpectrum, Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self,
      one_mul, trace_diagonal]
    have : ((∑ i, w i : ℝ) : ℂ) = 1 := by rw [h1]; simp
    simpa using this

/-- The trace distance between two operators with the same eigenvectors. -/
theorem traceDist_withSpectrum {σ : Matrix ι ι ℂ} (hσ : σ.IsHermitian) (w : ι → ℝ) :
    traceDist (withSpectrum hσ w) σ = (1 / 2) * ∑ i, |w i - hσ.eigenvalues i| := by
  have h1 : withSpectrum hσ w - σ = withSpectrum hσ fun i => w i - hσ.eigenvalues i := by
    calc withSpectrum hσ w - σ
        = withSpectrum hσ w - withSpectrum hσ hσ.eigenvalues := by
          rw [withSpectrum_eigenvalues hσ]
      _ = withSpectrum hσ fun i => w i - hσ.eigenvalues i := by
          rw [withSpectrum, withSpectrum, withSpectrum, ← map_sub, diagonal_sub]
          congr 2
          funext i
          simp
  rw [traceDist, h1, traceNorm_hermitian (withSpectrum_isHermitian hσ _),
    sum_eigenvalues_withSpectrum hσ _ _ fun x => |x|]

/-! ## 5. The exact range -/

/-- The entropies of the density operators within trace distance `δ` of `σ`. -/
def ballEntropies (σ : Matrix ι ι ℂ) (δ : ℝ) : Set ℝ :=
  {x | ∃ (ρ : Matrix ι ι ℂ) (h : IsDensityOperator ρ),
    traceDist ρ σ ≤ δ ∧ vonNeumannEntropy h.1.isHermitian = x}

/-- The distance between the sorted spectra is at most twice the trace distance (Mirsky). -/
private theorem spectra_dist {ρ σ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) {δ : ℝ}
    (hδ : traceDist ρ σ ≤ δ) : ∑ k, |hρ.eigenvalues₀ k - hσ.eigenvalues₀ k| ≤ 2 * δ := by
  have h := mirsky_unconditional hρ hσ
  rw [traceDist] at hδ
  linarith

omit [DecidableEq ι] in
private theorem nonempty_of_density {ρ : Matrix ι ι ℂ} (hρ : IsDensityOperator ρ) :
    Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := hρ.2
  simp [Matrix.trace] at this

private theorem sum_eigenvalues₀_density {ρ : Matrix ι ι ℂ} (hρ : IsDensityOperator ρ) :
    ∑ k, hρ.1.isHermitian.eigenvalues₀ k = 1 := by
  rw [sum_eigenvalues₀_eq_trace_re hρ.1.isHermitian, hρ.2, Complex.one_re]

/-- Cutting at `a` and filling up to `b ≤ a`, written with positive parts. -/
private theorem clamp_eq {a b : ℝ} (hab : b ≤ a) (x : ℝ) :
    min a (max b x) = x - max (x - a) 0 + max (b - x) 0 := by
  rcases le_total x b with h | h
  · rw [max_eq_left h, min_eq_right hab, max_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rcases le_total x a with h' | h'
    · rw [max_eq_right h, min_eq_right h', max_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · rw [max_eq_right h, min_eq_left h', max_eq_left (by linarith), max_eq_right (by linarith)]
      ring

/-- **Upper end of the entropy range.** Let `b ≤ a` be levels with
`∑ (sᵢ - a)₊ = ∑ (b - sᵢ)₊ = δ` for the eigenvalues `sᵢ` of `σ`. Every density operator within trace
distance `δ` of `σ` has at most the entropy of the spectrum of `σ` cut at `a` and filled up to `b`.
Levels exist by `exists_flatten_levels`. -/
theorem entropy_le_flattened {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityOperator ρ)
    (hσ : IsDensityOperator σ) {δ a b : ℝ} (hδ : traceDist ρ σ ≤ δ) (hab : b ≤ a)
    (h1 : ∑ i, max (hσ.1.isHermitian.eigenvalues i - a) 0 = δ)
    (h2 : ∑ i, max (b - hσ.1.isHermitian.eigenvalues i) 0 = δ) :
    vonNeumannEntropy hρ.1.isHermitian
      ≤ ∑ i, Real.negMulLog (min a (max b (hσ.1.isHermitian.eigenvalues i))) := by
  have hd := spectra_dist hρ.1.isHermitian hσ.1.isHermitian hδ
  rw [vonNeumannEntropy_eq_sum_negMulLog_eigenvalues₀ hρ.1.isHermitian,
    sum_eigenvalues_eq_sum_eigenvalues₀ hσ.1.isHermitian
      fun x => Real.negMulLog (min a (max b x))]
  rw [sum_eigenvalues_eq_sum_eigenvalues₀ hσ.1.isHermitian fun x => max (x - a) 0] at h1
  rw [sum_eigenvalues_eq_sum_eigenvalues₀ hσ.1.isHermitian fun x => max (b - x) 0] at h2
  have hs0 : ∀ k, 0 ≤ hσ.1.isHermitian.eigenvalues₀ k := fun k => (eigenvalues₀_mem_Icc hσ k).1
  rcases lt_or_ge 0 b with hb | hb
  · exact entropy_le_clamp (fun k => (eigenvalues₀_mem_Icc hρ k).1)
      (by rw [sum_eigenvalues₀_density hρ, sum_eigenvalues₀_density hσ]) hd hb hab h1 h2
  · -- the filling level is not positive, so `δ = 0` and nothing moves
    have hδ0 : δ = 0 := by
      rw [← h2]
      exact Finset.sum_eq_zero fun k _ => max_eq_right (by linarith [hs0 k])
    rw [hδ0, mul_zero] at hd
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => le_max_right _ _).1 (h1.trans hδ0)
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => le_max_right _ _).1 (h2.trans hδ0)
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => abs_nonneg _).1
      (le_antisymm hd (Finset.sum_nonneg fun k _ => abs_nonneg _))
    refine le_of_eq (Finset.sum_congr rfl fun k _ => ?_)
    rw [clamp_eq hab, h3 k (Finset.mem_univ k), h4 k (Finset.mem_univ k),
      sub_eq_zero.1 (abs_eq_zero.1 (h5 k (Finset.mem_univ k)))]
    simp

/-- **The upper end is attained**, so the entropy of the flattened spectrum is the largest entropy
in the ball. -/
theorem isGreatest_ballEntropies_flattened {σ : Matrix ι ι ℂ} (hσ : IsDensityOperator σ)
    {δ a b : ℝ} (hab : b ≤ a) (h1 : ∑ i, max (hσ.1.isHermitian.eigenvalues i - a) 0 = δ)
    (h2 : ∑ i, max (b - hσ.1.isHermitian.eigenvalues i) 0 = δ) :
    IsGreatest (ballEntropies σ δ)
      (∑ i, Real.negMulLog (min a (max b (hσ.1.isHermitian.eigenvalues i)))) := by
  constructor
  · have hs0 : ∀ i, 0 ≤ hσ.1.isHermitian.eigenvalues i := fun i => (eigenvalue_mem_Icc hσ i).1
    obtain ⟨i₀⟩ := nonempty_of_density hσ
    have ha : 0 ≤ a := by
      by_contra hneg
      rw [not_le] at hneg
      have h3 : δ = 0 := by
        rw [← h2]
        exact Finset.sum_eq_zero fun i _ => max_eq_right (by linarith [hs0 i])
      have h4 : max (hσ.1.isHermitian.eigenvalues i₀ - a) 0 ≤ δ := by
        rw [← h1]
        exact Finset.single_le_sum
          (f := fun i => max (hσ.1.isHermitian.eigenvalues i - a) 0)
          (fun i _ => le_max_right _ _) (Finset.mem_univ i₀)
      linarith [hs0 i₀, le_max_left (hσ.1.isHermitian.eigenvalues i₀ - a) 0]
    have hden := withSpectrum_isDensityOperator hσ.1.isHermitian
      (w := fun i => min a (max b (hσ.1.isHermitian.eigenvalues i)))
      (fun i => le_min ha ((hs0 i).trans (le_max_right _ _))) (by
        simp only [clamp_eq hab]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, sum_eigenvalues_density hσ]
        ring)
    refine ⟨_, hden, ?_, sum_eigenvalues_withSpectrum hσ.1.isHermitian _ _ Real.negMulLog⟩
    rw [traceDist_withSpectrum]
    have h5 : ∀ i, |min a (max b (hσ.1.isHermitian.eigenvalues i))
        - hσ.1.isHermitian.eigenvalues i| ≤ max (hσ.1.isHermitian.eigenvalues i - a) 0
          + max (b - hσ.1.isHermitian.eigenvalues i) 0 := by
      intro i
      have e1 := le_max_right (hσ.1.isHermitian.eigenvalues i - a) 0
      have e2 := le_max_right (b - hσ.1.isHermitian.eigenvalues i) 0
      rw [clamp_eq hab, abs_le]; constructor <;> linarith
    have h6 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h5 i
    rw [Finset.sum_add_distrib, h1, h2] at h6
    linarith
  · rintro x ⟨ρ, hρ, hδ, rfl⟩
    exact entropy_le_flattened hρ hσ hδ hab h1 h2

/-- The trace distance of `σ` to the maximally mixed state, in terms of the eigenvalues of `σ`. -/
private theorem maxMixed_eq {σ : Matrix ι ι ℂ} (hσ : σ.IsHermitian) (c : ℝ) :
    (c : ℂ) • (1 : Matrix ι ι ℂ) = withSpectrum hσ fun _ => c := by
  have h : diagonal (RCLike.ofReal ∘ (fun _ : ι => c) : ι → ℂ) = (c : ℂ) • (1 : Matrix ι ι ℂ) := by
    rw [smul_one_eq_diagonal]; rfl
  rw [withSpectrum, h, map_smul, map_one]

/-- **Levels exist.** If `δ` is at most the trace distance from `σ` to the maximally mixed state,
there are levels `b ≤ 1 / d ≤ a` as `entropy_le_flattened` needs them. -/
theorem exists_flatten_levels {σ : Matrix ι ι ℂ} (hσ : IsDensityOperator σ) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ traceDist ((((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) σ) :
    ∃ a b : ℝ, b ≤ (Fintype.card ι : ℝ)⁻¹ ∧ (Fintype.card ι : ℝ)⁻¹ ≤ a ∧
      ∑ i, max (hσ.1.isHermitian.eigenvalues i - a) 0 = δ ∧
      ∑ i, max (b - hσ.1.isHermitian.eigenvalues i) 0 = δ := by
  have hne := nonempty_of_density hσ
  set s := hσ.1.isHermitian.eigenvalues with hs
  set u : ℝ := (Fintype.card ι : ℝ)⁻¹ with hu
  have hcard : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ hcard
  have hsum : ∑ i, (s i - u) = 0 := by
    rw [Finset.sum_sub_distrib, sum_eigenvalues_density hσ, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hu, mul_inv_cancel₀ (by positivity), sub_self]
  have hT : traceDist ((u : ℂ) • (1 : Matrix ι ι ℂ)) σ = ∑ i, max (s i - u) 0 := by
    rw [maxMixed_eq hσ.1.isHermitian, traceDist_withSpectrum, Finset.mul_sum]
    have h : ∀ i, 1 / 2 * |u - s i| = max (s i - u) 0 - 1 / 2 * (s i - u) := by
      intro i
      rcases le_total (s i) u with h | h
      · rw [max_eq_right (by linarith), abs_of_nonneg (by linarith)]; ring
      · rw [max_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
    rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
    ring
  have hT' : ∑ i, max (u - s i) 0 = ∑ i, max (s i - u) 0 := by
    have h : ∀ i, max (u - s i) 0 = max (s i - u) 0 - (s i - u) := by
      intro i
      rcases le_total (s i) u with h | h
      · rw [max_eq_right (by linarith : s i - u ≤ 0), max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith : 0 ≤ s i - u), max_eq_right (by linarith)]; ring
    rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib, hsum, sub_zero]
  rw [hT] at hδ
  have hF : Continuous fun x : ℝ => ∑ i, max (s i - x) 0 := by fun_prop
  have hG : Continuous fun x : ℝ => ∑ i, max (x - s i) 0 := by fun_prop
  have hF1 : ∑ i, max (s i - 1) 0 = 0 := Finset.sum_eq_zero fun i _ =>
    max_eq_right (by linarith [(eigenvalue_mem_Icc hσ i).2])
  have hG0 : ∑ i, max (0 - s i) 0 = 0 := Finset.sum_eq_zero fun i _ =>
    max_eq_right (by linarith [(eigenvalue_mem_Icc hσ i).1])
  obtain ⟨a, ha, hFa⟩ := intermediate_value_Icc' hu1 hF.continuousOn
    (show δ ∈ Set.Icc _ _ from ⟨by simpa only [hF1] using hδ0, hδ⟩)
  obtain ⟨b, hb, hGb⟩ := intermediate_value_Icc hu0 hG.continuousOn
    (show δ ∈ Set.Icc _ _ from ⟨by simpa only [hG0] using hδ0, by simpa only [hT'] using hδ⟩)
  exact ⟨a, b, hb.2, ha.1, hFa, hGb⟩

/-- **If the maximally mixed state is in the ball, the largest entropy is `log d`.** With
`exists_flatten_levels` this covers every radius `δ ≥ 0`. -/
theorem isGreatest_ballEntropies_log_card {σ : Matrix ι ι ℂ} (hσ : IsDensityOperator σ) {δ : ℝ}
    (hδ : traceDist ((((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) σ ≤ δ) :
    IsGreatest (ballEntropies σ δ) (Real.log (Fintype.card ι)) := by
  have hne := nonempty_of_density hσ
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  constructor
  · rw [maxMixed_eq hσ.1.isHermitian] at hδ
    have hden := withSpectrum_isDensityOperator hσ.1.isHermitian
      (w := fun _ => (Fintype.card ι : ℝ)⁻¹) (fun _ => by positivity)
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne'])
    refine ⟨_, hden, hδ,
      (sum_eigenvalues_withSpectrum hσ.1.isHermitian _ _ Real.negMulLog).trans ?_⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.negMulLog, Real.log_inv]
    field_simp
  · rintro x ⟨ρ, hρ, -, rfl⟩
    exact vonNeumannEntropy_le_log_card hρ

/-- The eigenvalues of `A` in nonincreasing order as a sequence, followed by zeros. -/
noncomputable def sortedSpectrum {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (n : ℕ) : ℝ :=
  if h : n < Fintype.card ι then hA.eigenvalues₀ ⟨n, h⟩ else 0

private theorem sortedSpectrum_fin {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (k : Fin (Fintype.card ι)) : sortedSpectrum hA k = hA.eigenvalues₀ k := by
  simp [sortedSpectrum]

private theorem sortedSpectrum_nonneg {ρ : Matrix ι ι ℂ} (hρ : IsDensityOperator ρ) (n : ℕ) :
    0 ≤ sortedSpectrum hρ.1.isHermitian n := by
  unfold sortedSpectrum
  split_ifs with h
  · exact (eigenvalues₀_mem_Icc hρ _).1
  · exact le_rfl

private theorem sortedSpectrum_antitone {ρ : Matrix ι ι ℂ} (hρ : IsDensityOperator ρ) :
    Antitone (sortedSpectrum hρ.1.isHermitian) := by
  intro i j hij
  by_cases hj : j < Fintype.card ι
  · have hi : i < Fintype.card ι := hij.trans_lt hj
    rw [sortedSpectrum, sortedSpectrum, dite_eq_left hi, dite_eq_left hj]
    exact hρ.1.isHermitian.eigenvalues₀_antitone hij
  · have h0 : sortedSpectrum hρ.1.isHermitian j = 0 := by simp [sortedSpectrum, hj]
    rw [h0]; exact sortedSpectrum_nonneg hρ i

private theorem sum_sortedSpectrum {ρ : Matrix ι ι ℂ} (hρ : IsDensityOperator ρ) :
    ∑ i ∈ Finset.range (Fintype.card ι), sortedSpectrum hρ.1.isHermitian i = 1 := by
  rw [Finset.sum_range]
  simp only [sortedSpectrum_fin]
  exact sum_eigenvalues₀_density hρ

/-- **Lower end of the entropy range.** Every density operator within trace distance `δ` of `σ` has
at least the entropy of the sharpened spectrum of `σ`, in which `δ` is added to the largest
eigenvalue and taken from the smallest ones (up to a total of `1`). -/
theorem sharpened_entropy_le {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityOperator ρ)
    (hσ : IsDensityOperator σ) {δ : ℝ} (hδ : traceDist ρ σ ≤ δ) :
    ∑ k ∈ Finset.range (Fintype.card ι),
        Real.negMulLog (sharpen (sortedSpectrum hσ.1.isHermitian) δ k)
      ≤ vonNeumannEntropy hρ.1.isHermitian := by
  have hδ0 : 0 ≤ δ := (traceDist_nonneg ρ σ).trans hδ
  have hd := spectra_dist hρ.1.isHermitian hσ.1.isHermitian hδ
  have hS : vonNeumannEntropy hρ.1.isHermitian
      = ∑ k ∈ Finset.range (Fintype.card ι),
        Real.negMulLog (sortedSpectrum hρ.1.isHermitian k) := by
    rw [vonNeumannEntropy_eq_sum_negMulLog_eigenvalues₀, Finset.sum_range]
    simp only [sortedSpectrum_fin]
  rw [hS]
  set r := sortedSpectrum hρ.1.isHermitian with hr
  set s := sortedSpectrum hσ.1.isHermitian with hs
  have hd' : ∑ i ∈ Finset.range (Fintype.card ι), |r i - s i| ≤ 2 * δ := by
    rw [Finset.sum_range]
    simpa only [hr, hs, sortedSpectrum_fin] using hd
  have hr1 := sum_sortedSpectrum hρ
  have hs1 := sum_sortedSpectrum hσ
  refine sum_negMulLog_le_of_partialSum_le (sortedSpectrum_antitone hρ) (sortedSpectrum_nonneg hρ)
    (sharpen_nonneg (sortedSpectrum_nonneg hσ) hδ0) (fun k hk => ?_) ?_
  · rw [sum_sharpen, sharpenSum]
    by_cases h0 : k = 0
    · rw [ite_eq_left h0, h0]; simp
    · rw [ite_eq_right h0]
      have hsub : Finset.range k ⊆ Finset.range (Fintype.card ι) := Finset.range_mono hk
      refine le_min ?_ ?_
      · rw [← hr1]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => sortedSpectrum_nonneg hρ i
      · have h1 : ∑ i ∈ Finset.range k, (r i - s i)
            ≤ ∑ i ∈ Finset.range k, (1 / 2) * (|r i - s i| + (r i - s i)) :=
          Finset.sum_le_sum fun i _ => by linarith [le_abs_self (r i - s i)]
        have h2 : ∑ i ∈ Finset.range k, (1 / 2) * (|r i - s i| + (r i - s i))
            ≤ ∑ i ∈ Finset.range (Fintype.card ι), (1 / 2) * (|r i - s i| + (r i - s i)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => by
            linarith [neg_abs_le (r i - s i)]
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_sub_distrib (s := Finset.range (Fintype.card ι)), hr1, hs1] at h2
        rw [← Finset.mul_sum, Finset.sum_add_distrib] at h1
        rw [Finset.sum_sub_distrib] at h1 h2
        linarith
  · rw [sum_sharpen, sharpenSum_total hδ0 hs1, hr1]

/-- **The lower end is attained**, so the entropy of the sharpened spectrum is the smallest entropy
in the ball. -/
theorem isLeast_ballEntropies_sharpened {σ : Matrix ι ι ℂ} (hσ : IsDensityOperator σ) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    IsLeast (ballEntropies σ δ) (∑ k ∈ Finset.range (Fintype.card ι),
      Real.negMulLog (sharpen (sortedSpectrum hσ.1.isHermitian) δ k)) := by
  constructor
  · set s := sortedSpectrum hσ.1.isHermitian with hs
    let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
    have hsum : ∀ g : ℕ → ℝ, ∑ i, g (e.symm i : Fin (Fintype.card ι))
        = ∑ k ∈ Finset.range (Fintype.card ι), g k := by
      intro g
      rw [Finset.sum_range]
      exact e.symm.sum_comp fun k : Fin (Fintype.card ι) => g k
    have hev : ∀ i, hσ.1.isHermitian.eigenvalues i = s (e.symm i : Fin (Fintype.card ι)) :=
      fun i => (sortedSpectrum_fin hσ.1.isHermitian (e.symm i)).symm
    have hden := withSpectrum_isDensityOperator hσ.1.isHermitian
      (w := fun i => sharpen s δ (e.symm i : Fin (Fintype.card ι)))
      (fun i => sharpen_nonneg (sortedSpectrum_nonneg hσ) hδ _)
      (by rw [hsum fun k => sharpen s δ k, sum_sharpen,
        sharpenSum_total hδ (sum_sortedSpectrum hσ)])
    refine ⟨_, hden, ?_, (sum_eigenvalues_withSpectrum hσ.1.isHermitian _ _ Real.negMulLog).trans
      (hsum fun k => Real.negMulLog (sharpen s δ k))⟩
    rw [traceDist_withSpectrum]
    simp only [hev]
    rw [hsum fun k => |sharpen s δ k - s k|]
    have := sum_abs_sharpen_sub_le (sortedSpectrum_nonneg hσ) hδ (sum_sortedSpectrum hσ)
    linarith
  · rintro x ⟨ρ, hρ, hd, rfl⟩
    exact sharpened_entropy_le hρ hσ hd

/-! ## 6. Comparison with the worst-case window -/

/-- Every entropy in the ball lies in the sharp Fannes-Audenaert window of radius `δ`. -/
private theorem mem_window {σ : Matrix ι ι ℂ} (hσ : IsDensityOperator σ) {δ x : ℝ}
    (hd : 2 ≤ Fintype.card ι) (hδ : δ ≤ 1 - 1 / (Fintype.card ι : ℝ)) (hx : x ∈ ballEntropies σ δ) :
    |x - vonNeumannEntropy hσ.1.isHermitian| ≤ Real.qaryEntropy (Fintype.card ι) δ := by
  obtain ⟨ρ, hρ, hdist, rfl⟩ := hx
  have h0 := traceDist_nonneg ρ σ
  have h1 : traceNorm (ρ - σ) / 2 = traceDist ρ σ := by rw [traceDist]; ring
  have h2 := quantum_fannes_audenaert_sharp hρ hσ hd (by rw [h1]; linarith)
  rw [h1] at h2
  exact h2.trans ((Real.qaryEntropy_strictMonoOn hd).monotoneOn ⟨h0, hdist.trans hδ⟩
    ⟨h0.trans hdist, hδ⟩ hdist)

/-- **The upper end lies inside the sharp Fannes-Audenaert window** of the library. -/
theorem flattened_le_fannes_window {σ : Matrix ι ι ℂ} (hσ : IsDensityOperator σ) {δ a b : ℝ}
    (hd : 2 ≤ Fintype.card ι) (hδ : δ ≤ 1 - 1 / (Fintype.card ι : ℝ)) (hab : b ≤ a)
    (h1 : ∑ i, max (hσ.1.isHermitian.eigenvalues i - a) 0 = δ)
    (h2 : ∑ i, max (b - hσ.1.isHermitian.eigenvalues i) 0 = δ) :
    ∑ i, Real.negMulLog (min a (max b (hσ.1.isHermitian.eigenvalues i)))
      ≤ vonNeumannEntropy hσ.1.isHermitian + Real.qaryEntropy (Fintype.card ι) δ := by
  have h := (abs_le.1 (mem_window hσ hd hδ
    (isGreatest_ballEntropies_flattened hσ hab h1 h2).1)).2
  linarith

/-- **The upper end `log d` lies inside the sharp Fannes-Audenaert window**, when the maximally
mixed state is within `δ` of `σ`. -/
theorem log_card_le_fannes_window {σ : Matrix ι ι ℂ} (hσ : IsDensityOperator σ) {δ : ℝ}
    (hd : 2 ≤ Fintype.card ι)
    (hσδ : traceDist ((((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) σ ≤ δ)
    (hδ : δ ≤ 1 - 1 / (Fintype.card ι : ℝ)) :
    Real.log (Fintype.card ι)
      ≤ vonNeumannEntropy hσ.1.isHermitian + Real.qaryEntropy (Fintype.card ι) δ := by
  have h := (abs_le.1 (mem_window hσ hd hδ (isGreatest_ballEntropies_log_card hσ hσδ).1)).2
  linarith

/-- **The lower end lies inside the sharp Fannes-Audenaert window** of the library. -/
theorem fannes_window_le_sharpened {σ : Matrix ι ι ℂ} (hσ : IsDensityOperator σ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hd : 2 ≤ Fintype.card ι) (hδ : δ ≤ 1 - 1 / (Fintype.card ι : ℝ)) :
    vonNeumannEntropy hσ.1.isHermitian - Real.qaryEntropy (Fintype.card ι) δ
      ≤ ∑ k ∈ Finset.range (Fintype.card ι),
          Real.negMulLog (sharpen (sortedSpectrum hσ.1.isHermitian) δ k) := by
  have h := (abs_le.1 (mem_window hσ hd hδ (isLeast_ballEntropies_sharpened hσ hδ0).1)).1
  linarith

/-! ## 7. A numerical case -/

/-- A sum over the eigenvalues of a real diagonal matrix is the sum over its entries. -/
private theorem sum_eigenvalues_diagonal {w : ι → ℝ}
    (h : (diagonal (RCLike.ofReal ∘ w : ι → ℂ)).IsHermitian) (f : ℝ → ℝ) :
    ∑ i, f (h.eigenvalues i) = ∑ i, f (w i) := by
  have hms : Multiset.map h.eigenvalues Finset.univ.val = Multiset.map w Finset.univ.val := by
    have hofReal : Function.Injective (RCLike.ofReal : ℝ → ℂ) := Complex.ofReal_injective
    apply Multiset.map_injective hofReal
    rw [Multiset.map_map, Multiset.map_map, ← h.roots_charpoly_eq_eigenvalues,
      charpoly_diagonal, Finset.prod_eq_multiset_prod]
    rw [show (fun i => Polynomial.X - Polynomial.C ((RCLike.ofReal ∘ w : ι → ℂ) i))
          = (fun a => Polynomial.X - Polynomial.C a) ∘ (RCLike.ofReal ∘ w : ι → ℂ) from rfl,
      ← Multiset.map_map, Polynomial.roots_multiset_prod_X_sub_C]
  have h2 := congrArg (fun s => (Multiset.map f s).sum) hms
  simpa only [Multiset.map_map, Finset.sum_eq_multiset_sum, Function.comp_def] using h2

/-- The qubit state `diag(9/10, 1/10)`. -/
noncomputable def qubitExample : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal (RCLike.ofReal ∘ ![(9 / 10 : ℝ), 1 / 10])

/-- `diag(9/10, 1/10)` is a density operator. -/
theorem qubitExample_isDensityOperator : IsDensityOperator qubitExample := by
  constructor
  · refine Matrix.PosSemidef.diagonal fun i => ?_
    simp only [Pi.zero_apply, Function.comp_apply]
    refine Complex.zero_le_real.mpr ?_
    fin_cases i <;> norm_num
  · rw [qubitExample, trace_diagonal, Fin.sum_univ_two]
    norm_num [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- **A numerical case of the upper end.** For `σ = diag(9/10, 1/10)` and `δ = 1/20` the levels are
`a = 17/20` and `b = 3/20`, and the largest entropy in the ball is that of `(17/20, 3/20)`. -/
theorem isGreatest_ballEntropies_qubit : IsGreatest (ballEntropies qubitExample (1 / 20))
    (Real.negMulLog (17 / 20) + Real.negMulLog (3 / 20)) := by
  have hσ := qubitExample_isDensityOperator
  have hs : ∀ f : ℝ → ℝ, ∑ i, f (hσ.1.isHermitian.eigenvalues i) = f (9 / 10) + f (1 / 10) := by
    intro f
    refine (sum_eigenvalues_diagonal (w := ![(9 / 10 : ℝ), 1 / 10]) hσ.1.isHermitian f).trans ?_
    rw [Fin.sum_univ_two]
    rfl
  have h := isGreatest_ballEntropies_flattened hσ (a := 17 / 20) (b := 3 / 20) (δ := 1 / 20)
    (by norm_num) ((hs fun x => max (x - 17 / 20) 0).trans (by norm_num))
    ((hs fun x => max (3 / 20 - x) 0).trans (by norm_num))
  rw [hs fun x => Real.negMulLog (min (17 / 20) (max (3 / 20) x))] at h
  convert h using 3 <;> norm_num

end SKEFTHawking.QuantumNetwork
