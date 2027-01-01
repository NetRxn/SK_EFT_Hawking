/-
Noise thresholds that depend on the weight of the checks only.

Setting. As in `BoundedDegreeThreshold` and `RepeatedMeasurementThreshold`:
local stochastic noise at rate `p`, and minimum-weight decoding of each check
matrix separately. Every check has weight at most `w`. The number of checks per
qubit is not bounded.

Result. Below `rowThreshold w = 1 / (4 (w - 1)²)` the failure probability for a code
of distance at least `d ≥ 1` is at most `(n / (d (w - 1))) x^d / (1 - x)` per check
matrix, with `x = 2 (w - 1) √p = (p / rowThreshold w)^(1/2)`.

* `measure_decodingFailure_le_rowWeight_div`: one check matrix, one perfect
  measurement. `CSSCode.measure_failure_le_rowWeight_div`: both error types.
* `measure_repeated_decodingFailure_le_rowWeight_div` and
  `CSSCode.measure_repeated_failure_le_rowWeight_div`: `T` faulty rounds and a
  perfect one. The space-time checks have weight at most `w + 2`, so the rate is
  `rowThreshold (w + 2) = 1 / (4 (w + 1)²)`. The number of columns is then
  `N = n (T + 1) + |ρ| T`, and the prefactor is `N / (d (w + 1))`.
* The same names without `_div`: the bounds without the factor `1/d`, for every
  `d`. They follow from the sharper ones.
* `clusterThreshold_lt_rowThreshold_iff`: this rate is larger than the rate
  `clusterThreshold k` proved sufficient in `BoundedDegreeThreshold` exactly when
  `w - 1 < e k`.
* `ToricCode`: `1/36` for one perfect measurement, `1/100` for repeated
  measurement. The prefactor is linear in `L`.

Method. A wrong outcome comes with a minimal undetected set of `m ≥ d` columns,
at least half of them in error (`exists_minUndetected_cluster`). At most
`(w - 1)^(m - 1)` such sets contain a given column (`card_minUndetected_le`), so
there are at most `n (w - 1)^(m - 1) / m` of them, and there are at most `2^m`
choices of the half.

Reading the rates. They are lower bounds on thresholds, for local stochastic
noise and for code families whose distance grows faster than `log n`. If only
`d ≥ D log n`, the bound vanishes when `x < e^(-1/D)`; for bounded `d` it does not
vanish. In the statements about one check matrix, `p` is the rate of the one
error type which that matrix detects. In the statements about a CSS code, one
event per qubit covers both types, so `p` is the rate of "`X` or `Z`". If `X`
and `Z` flips are independent, each at rate `r`, that rate is `2r - r²`, not `r`.
The theorem about one check matrix, used once per type, then asks for
`r < rowThreshold w` only.

Source. The count, its use for decoding and the step from `w` to `w + 2` for
repeated measurement are due to Dumer, Kovalev and Pryadko, PRL 115, 050502
(arXiv:1412.6172), who treat independent noise. Their value per error type for
checks of weight four is slightly higher: about `0.0286`, from
`6 √(p (1 - p)) = 1` and printed there as `0.029`, against `1/36`. Nothing here is
claimed as new.

Not covered: faults inside the circuits that measure the checks, a faulty last
round, efficient decoding. Flagged losses are in `FlaggedLossThreshold`.
-/

import SKEFTHawking.FaultTolerance.MinimalUndetectedSets
import SKEFTHawking.FaultTolerance.RepeatedMeasurementThreshold

namespace SKEFTHawking.FaultTolerance

open Finset Matrix MeasureTheory
open scoped ENNReal NNReal

variable {ι ρ ρ' : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The rate -/

/-- The rate `1 / (4 (w - 1)²)`: a threshold for checks of weight at most `w`. -/
noncomputable def rowThreshold (w : ℕ) : ℝ := 1 / (4 * ((w : ℝ) - 1) ^ 2)

/-- The rate is positive for `w ≥ 2`. -/
theorem rowThreshold_pos {w : ℕ} (hw : 2 ≤ w) : 0 < rowThreshold w := by
  have : (0 : ℝ) < (w : ℝ) - 1 := by
    have : (2 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  unfold rowThreshold; positivity

/-- `√(p / p₀) = 2(w-1)√p`. For negative `p` both sides are zero, because the real
square root of a negative number is zero by convention. -/
theorem sqrt_div_rowThreshold {w : ℕ} (hw : 2 ≤ w) (p : ℝ) :
    √(p / rowThreshold w) = 2 * ((w : ℝ) - 1) * √p := by
  have h : (0 : ℝ) ≤ (w : ℝ) - 1 := by
    have : (2 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  rw [rowThreshold, div_div_eq_mul_div, div_one, mul_comm,
    show 4 * ((w : ℝ) - 1) ^ 2 = (2 * ((w : ℝ) - 1)) ^ 2 by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- Below the rate, the ratio `√(p / p₀)` of the geometric series is less than one. -/
theorem sqrt_div_rowThreshold_lt_one {w : ℕ} (hw : 2 ≤ w) {p : ℝ} (hp : p < rowThreshold w) :
    √(p / rowThreshold w) < 1 := by
  rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (rowThreshold_pos hw)]; exact hp

/-- The condition `2(w-1)√p < 1` says that `p` is below `1 / (4 (w - 1)²)`. For
negative `p` both sides hold, the right one because `√p = 0` by convention. -/
theorem lt_rowThreshold_iff {w : ℕ} (hw : 2 ≤ w) (p : ℝ) :
    p < rowThreshold w ↔ 2 * ((w : ℝ) - 1) * √p < 1 := by
  rw [← sqrt_div_rowThreshold hw, Real.sqrt_lt' one_pos, one_pow,
    div_lt_one (rowThreshold_pos hw)]

/-- The bound in the form `(p / p₀)^(d/2)`. -/
theorem sqrt_div_rowThreshold_pow_eq_rpow {w : ℕ} (hw : 2 ≤ w) (p : ℝ≥0) (d : ℕ) :
    √(p / rowThreshold w) ^ d = ((p : ℝ) / rowThreshold w) ^ ((d : ℝ) / 2) := by
  have : 0 ≤ (p : ℝ) / rowThreshold w := div_nonneg p.coe_nonneg (rowThreshold_pos hw).le
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul this]
  congr 1; ring

/-! ### Comparison with the rate from the degree of the qubit graph

Both rates are proved sufficient. The comparison says which statement covers
more noise rates; it does not compare the true thresholds of any codes. -/

/-- **Comparison of the two rates.** `rowThreshold w` exceeds `clusterThreshold k`
exactly when `w - 1 < e k`. The hypothesis `2 ≤ w` is needed: at `w = 1` the
right-hand side holds, but `rowThreshold 1 = 0` by the convention `1 / 0 = 0`. If
some row has `w` nonzero entries and every qubit has degree at most `k + 1`, then
`w - 1 ≤ k + 1 < e k`, so for `k ≥ 1` the comparison fails only when `w` is not attained. -/
theorem clusterThreshold_lt_rowThreshold_iff {w k : ℕ} (hw : 2 ≤ w) (hk : 1 ≤ k) :
    clusterThreshold k < rowThreshold w ↔ (w : ℝ) - 1 < Real.exp 1 * k := by
  have hw' : (2 : ℝ) ≤ w := by exact_mod_cast hw
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hpos : (0 : ℝ) < (w : ℝ) - 1 := by linarith
  rw [clusterThreshold, rowThreshold,
    show 4 * ((w : ℝ) - 1) ^ 2 = (2 * ((w : ℝ) - 1)) ^ 2 by ring,
    one_div_lt_one_div (by positivity) (by positivity),
    pow_lt_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero]
  constructor <;> intro h <;> linarith

/-- `rowThreshold w` exceeds `clusterThreshold k` whenever `w - 1 ≤ k + 1`. -/
theorem clusterThreshold_lt_rowThreshold {w k : ℕ} (hw : 2 ≤ w) (hk : 1 ≤ k)
    (h : w - 1 ≤ k + 1) : clusterThreshold k < rowThreshold w := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h' : (w : ℝ) ≤ k + 2 := by exact_mod_cast (by omega : w ≤ k + 2)
  have he := Real.exp_one_gt_d9
  refine (clusterThreshold_lt_rowThreshold_iff hw hk).2 ?_
  nlinarith [mul_le_mul_of_nonneg_right he.le (zero_le_one.trans hk')]

/-- One perfect measurement: under the hypothesis `c(w-1) ≤ k + 1` of
`CSSCode.measure_failure_le`, with `c ≥ 1`, the rate here is the larger one. -/
theorem clusterThreshold_lt_rowThreshold_of_degree {w c k : ℕ} (hw : 2 ≤ w) (hc : 1 ≤ c)
    (hk : 1 ≤ k) (hwc : c * (w - 1) ≤ k + 1) : clusterThreshold k < rowThreshold w :=
  clusterThreshold_lt_rowThreshold hw hk ((Nat.le_mul_of_pos_left _ hc).trans hwc)

/-- Repeated measurement: under the hypothesis `max c 2 · (w+1) ≤ k + 1` of
`CSSCode.measure_repeated_failure_le` the rate here is the larger one. -/
theorem clusterThreshold_lt_rowThreshold_of_repeated {w c k : ℕ} (hk : 1 ≤ k)
    (hwc : max c 2 * (w + 1) ≤ k + 1) : clusterThreshold k < rowThreshold (w + 2) :=
  clusterThreshold_lt_rowThreshold (by omega) hk
    ((Nat.le_mul_of_pos_left (w + 1) (by omega : 0 < max c 2)).trans hwc)

/-! ### One perfect measurement -/

variable {Ω : Type*} [MeasurableSpace Ω]

omit [DecidableEq ι] in
/-- A vector outside a submodule is nonzero, so a lower bound `d` on its weight
can be replaced by `max d 1`. -/
private theorem max_one_le_card {W : Submodule (ZMod 2) (ι → ZMod 2)} {d : ℕ}
    {c : ι → ZMod 2} (hW : c ∉ W) (h : d ≤ (binSupp c).card) :
    max d 1 ≤ (binSupp c).card := by
  refine max_le h (card_pos.2 (ne_empty_iff_nonempty.1 fun h0 => hW ?_))
  have hc : c = 0 := funext fun i => by
    by_contra hi
    exact notMem_empty i (h0 ▸ mem_binSupp.2 hi)
  exact hc ▸ W.zero_mem

/-- **Failure probability for one check matrix, from the row weight.** Let every
row of `H` have at most `w ≥ 2` nonzero entries, and let every zero-syndrome
vector outside `W` have weight at least `d ≥ 1`. If the errors `e ω` are supported
on locations that fail with local stochastic noise at rate `p` and
`x = 2(w-1)√p < 1`, then minimum-weight decoding leaves a residual outside `W`
with probability at most `(n/(d(w-1))) x^d / (1 - x)`. The number of rows through a
column is not restricted. -/
theorem measure_decodingFailure_le_of_sqrt_div {H : Matrix ρ ι (ZMod 2)}
    {W : Submodule (ZMod 2) (ι → ZMod 2)} {d w : ℕ} (hw : 2 ≤ w)
    (hrow : ∀ r, (univ.filter fun i => H r i ≠ 0).card ≤ w) (hd1 : 1 ≤ d)
    (hd : ∀ c : ι → ZMod 2, H *ᵥ c = 0 → c ∉ W → d ≤ (binSupp c).card)
    {D : (ρ → ZMod 2) → ι → ZMod 2} (hD : IsMinWeightDecoder H D)
    {μ : Measure Ω} {fail : ι → Set Ω} {p : ℝ≥0} (hloc : LocalStoch μ fail p)
    (hp : 2 * ((w : ℝ) - 1) * √(p : ℝ) < 1)
    {e : Ω → ι → ZMod 2} (he : ∀ ω i, e ω i ≠ 0 → ω ∈ fail i) :
    μ {ω | e ω + D (H *ᵥ e ω) ∉ W} ≤
      ENNReal.ofReal (Fintype.card ι / (d * ((w : ℝ) - 1)) *
        ((2 * ((w : ℝ) - 1) * √(p : ℝ)) ^ d / (1 - 2 * ((w : ℝ) - 1) * √(p : ℝ)))) := by
  have hw' : (1 : ℝ) ≤ (w : ℝ) - 1 := by
    have : (2 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  refine hloc.measure_le_of_count_div (P := MinUndetected H) (N := fun m => (w - 1) ^ (m - 1))
    (by linarith) hw' (fun m hm => le_of_eq ?_) (fun v m => card_minUndetected_le hrow v) hp hd1
    fun ω hω => ?_
  · rw [Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one, ← pow_succ', Nat.sub_add_cancel hm]
  · obtain ⟨K, -, hK, -, hdK, hhalf⟩ := exists_minUndetected_cluster hd hD hω
    exact ⟨K, binSupp (e ω), hK, hdK, hhalf, fun i hi => he ω i (mem_binSupp.1 hi)⟩

/-- **Failure probability for one check matrix, from the row weight.** Let every
row of `H` have at most `w ≥ 2` nonzero entries, and let every zero-syndrome
vector outside `W` have weight at least `d`. If the errors `e ω` are supported on
locations that fail with local stochastic noise at rate `p` and
`x = 2(w-1)√p < 1`, then minimum-weight decoding leaves a residual outside `W`
with probability at most `(n/(w-1)) x^d / (1 - x)`. The number of rows through a
column is not restricted. For `d ≥ 1`, `measure_decodingFailure_le_of_sqrt_div` has
the further factor `1/d`. -/
theorem measure_decodingFailure_le_of_sqrt {H : Matrix ρ ι (ZMod 2)}
    {W : Submodule (ZMod 2) (ι → ZMod 2)} {d w : ℕ} (hw : 2 ≤ w)
    (hrow : ∀ r, (univ.filter fun i => H r i ≠ 0).card ≤ w)
    (hd : ∀ c : ι → ZMod 2, H *ᵥ c = 0 → c ∉ W → d ≤ (binSupp c).card)
    {D : (ρ → ZMod 2) → ι → ZMod 2} (hD : IsMinWeightDecoder H D)
    {μ : Measure Ω} {fail : ι → Set Ω} {p : ℝ≥0} (hloc : LocalStoch μ fail p)
    (hp : 2 * ((w : ℝ) - 1) * √(p : ℝ) < 1)
    {e : Ω → ι → ZMod 2} (he : ∀ ω i, e ω i ≠ 0 → ω ∈ fail i) :
    μ {ω | e ω + D (H *ᵥ e ω) ∉ W} ≤
      ENNReal.ofReal (Fintype.card ι / ((w : ℝ) - 1) *
        ((2 * ((w : ℝ) - 1) * √(p : ℝ)) ^ d / (1 - 2 * ((w : ℝ) - 1) * √(p : ℝ)))) := by
  have hw' : (0 : ℝ) < (w : ℝ) - 1 := by
    have : (2 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  exact (measure_decodingFailure_le_of_sqrt_div hw hrow (le_max_right d 1)
    (fun c hc hW => max_one_le_card hW (hd c hc hW)) hD hloc hp he).trans
    (ENNReal.ofReal_le_ofReal
      (div_max_mul_geom_le (Nat.cast_nonneg _) hw' (by positivity) hp d))

/-- **Threshold for one check matrix, from the row weight.** The bound of
`measure_decodingFailure_le_of_sqrt_div` for `p < p₀ = 1/(4(w-1)²)`, written as
`(n/(d(w-1))) (p/p₀)^(d/2) / (1 - (p/p₀)^(1/2))`. -/
theorem measure_decodingFailure_le_rowWeight_div {H : Matrix ρ ι (ZMod 2)}
    {W : Submodule (ZMod 2) (ι → ZMod 2)} {d w : ℕ} (hw : 2 ≤ w)
    (hrow : ∀ r, (univ.filter fun i => H r i ≠ 0).card ≤ w) (hd1 : 1 ≤ d)
    (hd : ∀ c : ι → ZMod 2, H *ᵥ c = 0 → c ∉ W → d ≤ (binSupp c).card)
    {D : (ρ → ZMod 2) → ι → ZMod 2} (hD : IsMinWeightDecoder H D)
    {μ : Measure Ω} {fail : ι → Set Ω} {p : ℝ≥0} (hloc : LocalStoch μ fail p)
    (hp : (p : ℝ) < rowThreshold w)
    {e : Ω → ι → ZMod 2} (he : ∀ ω i, e ω i ≠ 0 → ω ∈ fail i) :
    μ {ω | e ω + D (H *ᵥ e ω) ∉ W} ≤
      ENNReal.ofReal (Fintype.card ι / (d * ((w : ℝ) - 1)) * (√(p / rowThreshold w) ^ d /
        (1 - √(p / rowThreshold w)))) := by
  rw [sqrt_div_rowThreshold hw]
  exact measure_decodingFailure_le_of_sqrt_div hw hrow hd1 hd hD hloc
    ((lt_rowThreshold_iff hw _).1 hp) he

/-- **Threshold for one check matrix, from the row weight.** The bound of
`measure_decodingFailure_le_of_sqrt` for `p < p₀ = 1/(4(w-1)²)`, written as
`(n/(w-1)) (p/p₀)^(d/2) / (1 - (p/p₀)^(1/2))`. -/
theorem measure_decodingFailure_le_rowWeight {H : Matrix ρ ι (ZMod 2)}
    {W : Submodule (ZMod 2) (ι → ZMod 2)} {d w : ℕ} (hw : 2 ≤ w)
    (hrow : ∀ r, (univ.filter fun i => H r i ≠ 0).card ≤ w)
    (hd : ∀ c : ι → ZMod 2, H *ᵥ c = 0 → c ∉ W → d ≤ (binSupp c).card)
    {D : (ρ → ZMod 2) → ι → ZMod 2} (hD : IsMinWeightDecoder H D)
    {μ : Measure Ω} {fail : ι → Set Ω} {p : ℝ≥0} (hloc : LocalStoch μ fail p)
    (hp : (p : ℝ) < rowThreshold w)
    {e : Ω → ι → ZMod 2} (he : ∀ ω i, e ω i ≠ 0 → ω ∈ fail i) :
    μ {ω | e ω + D (H *ᵥ e ω) ∉ W} ≤
      ENNReal.ofReal (Fintype.card ι / ((w : ℝ) - 1) * (√(p / rowThreshold w) ^ d /
        (1 - √(p / rowThreshold w)))) := by
  rw [sqrt_div_rowThreshold hw]
  exact measure_decodingFailure_le_of_sqrt hw hrow hd hD hloc ((lt_rowThreshold_iff hw _).1 hp) he

namespace CSSCode

omit [DecidableEq ι] in
/-- A nontrivial logical operator is nonzero, so a lower bound `d` on the distance
can be replaced by `max d 1`. -/
theorem DistanceAtLeast.max_one {Q : CSSCode ρ ρ' ι} {d : ℕ} (hd : Q.DistanceAtLeast d) :
    Q.DistanceAtLeast (max d 1) :=
  ⟨fun c hc hW => max_one_le_card hW (hd.1 c hc hW),
    fun c hc hW => max_one_le_card hW (hd.2 c hc hW)⟩

/-- **Threshold for CSS codes, from the check weight.** Let every check of both
types have weight at most `w ≥ 2`, and let the distance be at least `d ≥ 1`. If the
qubits fail with local stochastic noise at rate `p < p₀ = 1/(4(w-1)²)`, separate
minimum-weight decoding of the two types fails with probability at most
`(2n/(d(w-1))) (p/p₀)^(d/2) / (1 - (p/p₀)^(1/2))`. The number of checks per qubit is
not restricted. The event `fail i` covers `X` and `Z` errors on qubit `i` together:
for independent `X` and `Z` flips at rate `r` each, `p` is `2r - r²`. -/
theorem measure_failure_le_rowWeight_div (Q : CSSCode ρ ρ' ι) {d w : ℕ}
    (hd : Q.DistanceAtLeast d) (hd1 : 1 ≤ d) (hw : 2 ≤ w)
    (hrowX : ∀ r, (univ.filter fun i => Q.HX r i ≠ 0).card ≤ w)
    (hrowZ : ∀ r, (univ.filter fun i => Q.HZ r i ≠ 0).card ≤ w)
    {DX : (ρ' → ZMod 2) → ι → ZMod 2} (hDX : IsMinWeightDecoder Q.HZ DX)
    {DZ : (ρ → ZMod 2) → ι → ZMod 2} (hDZ : IsMinWeightDecoder Q.HX DZ)
    {μ : Measure Ω} {fail : ι → Set Ω} {p : ℝ≥0} (hloc : LocalStoch μ fail p)
    (hp : (p : ℝ) < rowThreshold w)
    {eX eZ : Ω → ι → ZMod 2} (heX : ∀ ω i, eX ω i ≠ 0 → ω ∈ fail i)
    (heZ : ∀ ω i, eZ ω i ≠ 0 → ω ∈ fail i) :
    μ {ω | Q.LogicalFailure DX DZ (eX ω) (eZ ω)} ≤
      ENNReal.ofReal (2 * Fintype.card ι / (d * ((w : ℝ) - 1)) *
        (((p : ℝ) / rowThreshold w) ^ ((d : ℝ) / 2) / (1 - √(p / rowThreshold w)))) := by
  have h1 := measure_decodingFailure_le_rowWeight_div hw hrowZ hd1 hd.1 hDX hloc hp heX
  have h2 := measure_decodingFailure_le_rowWeight_div hw hrowX hd1 hd.2 hDZ hloc hp heZ
  have hx1 := sqrt_div_rowThreshold_lt_one hw hp
  have hw' : (0 : ℝ) ≤ (w : ℝ) - 1 := by
    have : (2 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  refine (measure_union_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  have hnn : 0 ≤ (Fintype.card ι : ℝ) / (d * ((w : ℝ) - 1)) *
      (√((p : ℝ) / rowThreshold w) ^ d / (1 - √((p : ℝ) / rowThreshold w))) :=
    mul_nonneg (by positivity) (div_nonneg (by positivity) (by linarith))
  rw [← ENNReal.ofReal_add hnn hnn, ← sqrt_div_rowThreshold_pow_eq_rpow hw]
  congr 1; ring

/-- **Threshold for CSS codes, from the check weight.** Let every check of both
types have weight at most `w ≥ 2`. If the qubits fail with local stochastic noise
at rate `p < p₀ = 1/(4(w-1)²)`, separate minimum-weight decoding of the two types
fails with probability at most `(2n/(w-1)) (p/p₀)^(d/2) / (1 - (p/p₀)^(1/2))`.
The number of checks per qubit is not restricted. The event `fail i` covers `X`
and `Z` errors on qubit `i` together: for independent `X` and `Z` flips at rate
`r` each, `p` is `2r - r²`. -/
theorem measure_failure_le_rowWeight (Q : CSSCode ρ ρ' ι) {d w : ℕ}
    (hd : Q.DistanceAtLeast d) (hw : 2 ≤ w)
    (hrowX : ∀ r, (univ.filter fun i => Q.HX r i ≠ 0).card ≤ w)
    (hrowZ : ∀ r, (univ.filter fun i => Q.HZ r i ≠ 0).card ≤ w)
    {DX : (ρ' → ZMod 2) → ι → ZMod 2} (hDX : IsMinWeightDecoder Q.HZ DX)
    {DZ : (ρ → ZMod 2) → ι → ZMod 2} (hDZ : IsMinWeightDecoder Q.HX DZ)
    {μ : Measure Ω} {fail : ι → Set Ω} {p : ℝ≥0} (hloc : LocalStoch μ fail p)
    (hp : (p : ℝ) < rowThreshold w)
    {eX eZ : Ω → ι → ZMod 2} (heX : ∀ ω i, eX ω i ≠ 0 → ω ∈ fail i)
    (heZ : ∀ ω i, eZ ω i ≠ 0 → ω ∈ fail i) :
    μ {ω | Q.LogicalFailure DX DZ (eX ω) (eZ ω)} ≤
      ENNReal.ofReal (2 * Fintype.card ι / ((w : ℝ) - 1) *
        (((p : ℝ) / rowThreshold w) ^ ((d : ℝ) / 2) / (1 - √(p / rowThreshold w)))) := by
  have hw' : (0 : ℝ) < (w : ℝ) - 1 := by
    have : (2 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  refine (Q.measure_failure_le_rowWeight_div hd.max_one (le_max_right d 1) hw hrowX hrowZ hDX hDZ
    hloc hp heX heZ).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← sqrt_div_rowThreshold_pow_eq_rpow hw p (max d 1),
    ← sqrt_div_rowThreshold_pow_eq_rpow hw p d]
  exact div_max_mul_geom_le (by positivity) hw' (by positivity)
    (sqrt_div_rowThreshold_lt_one hw hp) d

end CSSCode

/-! ### Repeated faulty measurement -/

section Repeated

variable [Fintype ρ] [DecidableEq ρ] {T : ℕ}

/-- **Threshold for one check matrix with repeated measurement, from the row
weight.** The checks of `H` have weight at most `w`, and every zero-syndrome vector
outside `W` has weight at least `d ≥ 1`. After `T` faulty rounds and a perfect one,
with local stochastic noise at rate `p < p₀ = 1/(4(w+1)²)` on qubits and measured
bits, the error left by minimum-weight decoding of the record is outside `W` with
probability at most `(N/(d(w+1))) (p/p₀)^(d/2) / (1 - (p/p₀)^(1/2))`, where
`N = n(T+1) + |ρ|T` is the number of space-time locations. -/
theorem measure_repeated_decodingFailure_le_rowWeight_div {H : Matrix ρ ι (ZMod 2)}
    {W : Submodule (ZMod 2) (ι → ZMod 2)} {d w : ℕ}
    (hrow : ∀ r, (univ.filter fun i => H r i ≠ 0).card ≤ w) (hd1 : 1 ≤ d)
    (hd : ∀ x : ι → ZMod 2, H *ᵥ x = 0 → x ∉ W → d ≤ (binSupp x).card)
    {D : (Fin (T + 1) → ρ → ZMod 2) → Loc ι ρ T → ZMod 2} (hD : IsMinWeightHistoryDecoder H D)
    {μ : Measure Ω} {fail : Loc ι ρ T → Set Ω} {p : ℝ≥0} (hloc : LocalStoch μ fail p)
    (hp : (p : ℝ) < rowThreshold (w + 2))
    {h : Ω → Loc ι ρ T → ZMod 2} (hh : ∀ ω x, h ω x ≠ 0 → ω ∈ fail x) :
    μ {ω | total (h ω) + total (D (record H (h ω))) ∉ W} ≤
      ENNReal.ofReal ((Fintype.card ι * (T + 1) + Fintype.card ρ * T : ℕ) / (d * ((w : ℝ) + 1)) *
        (√(p / rowThreshold (w + 2)) ^ d / (1 - √(p / rowThreshold (w + 2))))) := by
  obtain ⟨D', hD', hDD'⟩ := exists_decoder_of_history hD
  have hmain := measure_decodingFailure_le_rowWeight_div (W := W.comap total)
    (by omega : 2 ≤ w + 2) (historyMatrix_row_card hrow) hd1
    (fun x hx hxW => (hd _ (mulVec_total_eq_zero hx) hxW).trans (card_binSupp_total_le x))
    hD' hloc hp hh
  have hcard : Fintype.card (Loc ι ρ T) = Fintype.card ι * (T + 1) + Fintype.card ρ * T := by
    simp [mul_comm]
  have hw : ((w + 2 : ℕ) : ℝ) - 1 = (w : ℝ) + 1 := by push_cast; ring
  rw [hcard, hw] at hmain
  refine le_trans (le_of_eq ?_) hmain
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Submodule.mem_comap, map_add, hDD']

/-- **Threshold for one check matrix with repeated measurement, from the row
weight.** The checks of `H` have weight at most `w`. After `T` faulty rounds and a
perfect one, with local stochastic noise at rate `p < p₀ = 1/(4(w+1)²)` on qubits
and measured bits, the error left by minimum-weight decoding of the record is
outside `W` with probability at most `(N/(w+1)) (p/p₀)^(d/2) / (1 - (p/p₀)^(1/2))`,
where `N = n(T+1) + |ρ|T` is the number of space-time locations. -/
theorem measure_repeated_decodingFailure_le_rowWeight {H : Matrix ρ ι (ZMod 2)}
    {W : Submodule (ZMod 2) (ι → ZMod 2)} {d w : ℕ}
    (hrow : ∀ r, (univ.filter fun i => H r i ≠ 0).card ≤ w)
    (hd : ∀ x : ι → ZMod 2, H *ᵥ x = 0 → x ∉ W → d ≤ (binSupp x).card)
    {D : (Fin (T + 1) → ρ → ZMod 2) → Loc ι ρ T → ZMod 2} (hD : IsMinWeightHistoryDecoder H D)
    {μ : Measure Ω} {fail : Loc ι ρ T → Set Ω} {p : ℝ≥0} (hloc : LocalStoch μ fail p)
    (hp : (p : ℝ) < rowThreshold (w + 2))
    {h : Ω → Loc ι ρ T → ZMod 2} (hh : ∀ ω x, h ω x ≠ 0 → ω ∈ fail x) :
    μ {ω | total (h ω) + total (D (record H (h ω))) ∉ W} ≤
      ENNReal.ofReal ((Fintype.card ι * (T + 1) + Fintype.card ρ * T : ℕ) / ((w : ℝ) + 1) *
        (√(p / rowThreshold (w + 2)) ^ d / (1 - √(p / rowThreshold (w + 2))))) := by
  exact (measure_repeated_decodingFailure_le_rowWeight_div hrow (le_max_right d 1)
    (fun x hx hW => max_one_le_card hW (hd x hx hW)) hD hloc hp hh).trans
    (ENNReal.ofReal_le_ofReal (div_max_mul_geom_le (Nat.cast_nonneg _) (by positivity)
      (by positivity) (sqrt_div_rowThreshold_lt_one (by omega) hp) d))

/-- **Threshold for CSS codes with repeated faulty measurement, from the check
weight.** Checks of both types have weight at most `w`, and the distance is at least
`d ≥ 1`. Qubit errors before each of `T + 1` rounds and flips in the first `T`
rounds are local stochastic noise at rate `p < p₀ = 1/(4(w+1)²)`; the last round is
perfect. Then separate minimum-weight decoding of the two records fails with
probability at most
`((2n(T+1) + (|ρ|+|ρ'|)T) / (d(w+1))) (p/p₀)^(d/2) / (1 - (p/p₀)^(1/2))`. The number
of checks per qubit is not restricted. One event per qubit and round covers `X`
and `Z` errors together: for independent `X` and `Z` flips at rate `r` each, it
has probability `2r - r²`. -/
theorem CSSCode.measure_repeated_failure_le_rowWeight_div [Fintype ρ'] [DecidableEq ρ']
    (Q : CSSCode ρ ρ' ι) {d w : ℕ} (hd : Q.DistanceAtLeast d) (hd1 : 1 ≤ d)
    (hrowX : ∀ r, (univ.filter fun i => Q.HX r i ≠ 0).card ≤ w)
    (hrowZ : ∀ r, (univ.filter fun i => Q.HZ r i ≠ 0).card ≤ w)
    {DX : (Fin (T + 1) → ρ' → ZMod 2) → Loc ι ρ' T → ZMod 2}
    (hDX : IsMinWeightHistoryDecoder Q.HZ DX)
    {DZ : (Fin (T + 1) → ρ → ZMod 2) → Loc ι ρ T → ZMod 2}
    (hDZ : IsMinWeightHistoryDecoder Q.HX DZ)
    {μ : Measure Ω} {fail : Loc ι (ρ ⊕ ρ') T → Set Ω} {p : ℝ≥0} (hloc : LocalStoch μ fail p)
    (hp : (p : ℝ) < rowThreshold (w + 2))
    {hX : Ω → Loc ι ρ' T → ZMod 2} {hZ : Ω → Loc ι ρ T → ZMod 2}
    (hXq : ∀ ω y, hX ω (.inl y) ≠ 0 → ω ∈ fail (.inl y))
    (hXf : ∀ ω t r, hX ω (.inr (t, r)) ≠ 0 → ω ∈ fail (.inr (t, .inr r)))
    (hZq : ∀ ω y, hZ ω (.inl y) ≠ 0 → ω ∈ fail (.inl y))
    (hZf : ∀ ω t r, hZ ω (.inr (t, r)) ≠ 0 → ω ∈ fail (.inr (t, .inl r))) :
    μ {ω | Q.RepeatedFailure DX DZ (hX ω) (hZ ω)} ≤
      ENNReal.ofReal ((2 * Fintype.card ι * (T + 1) +
          (Fintype.card ρ + Fintype.card ρ') * T) / (d * ((w : ℝ) + 1)) *
        (((p : ℝ) / rowThreshold (w + 2)) ^ ((d : ℝ) / 2) /
          (1 - √(p / rowThreshold (w + 2))))) := by
  let fX : Loc ι ρ' T → Loc ι (ρ ⊕ ρ') T := Sum.map id (Prod.map id .inr)
  let fZ : Loc ι ρ T → Loc ι (ρ ⊕ ρ') T := Sum.map id (Prod.map id .inl)
  have hfX : Function.Injective fX :=
    Function.injective_id.sumMap (Function.injective_id.prodMap Sum.inr_injective)
  have hfZ : Function.Injective fZ :=
    Function.injective_id.sumMap (Function.injective_id.prodMap Sum.inl_injective)
  have h1 := measure_repeated_decodingFailure_le_rowWeight_div hrowZ hd1 hd.1 hDX
    (hloc.comp_injective hfX) hp (h := hX) (by
      rintro ω (y | ⟨t, r⟩) hne
      exacts [hXq ω y hne, hXf ω t r hne])
  have h2 := measure_repeated_decodingFailure_le_rowWeight_div hrowX hd1 hd.2 hDZ
    (hloc.comp_injective hfZ) hp (h := hZ) (by
      rintro ω (y | ⟨t, r⟩) hne
      exacts [hZq ω y hne, hZf ω t r hne])
  have hw : 2 ≤ w + 2 := by omega
  have hx1 := sqrt_div_rowThreshold_lt_one hw hp
  have hq : 0 ≤ √((p : ℝ) / rowThreshold (w + 2)) ^ d /
      (1 - √((p : ℝ) / rowThreshold (w + 2))) :=
    div_nonneg (by positivity) (by linarith)
  refine (measure_union_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) hq) (mul_nonneg (by positivity) hq),
    ← sqrt_div_rowThreshold_pow_eq_rpow hw]
  congr 1; push_cast; ring

/-- **Threshold for CSS codes with repeated faulty measurement, from the check
weight.** Checks of both types have weight at most `w`. Qubit errors before each
of `T + 1` rounds and flips in the first `T` rounds are local stochastic noise at
rate `p < p₀ = 1/(4(w+1)²)`; the last round is perfect. Then separate
minimum-weight decoding of the two records fails with probability at most
`((2n(T+1) + (|ρ|+|ρ'|)T) / (w+1)) (p/p₀)^(d/2) / (1 - (p/p₀)^(1/2))`. The number
of checks per qubit is not restricted. One event per qubit and round covers `X`
and `Z` errors together: for independent `X` and `Z` flips at rate `r` each, it
has probability `2r - r²`. -/
theorem CSSCode.measure_repeated_failure_le_rowWeight [Fintype ρ'] [DecidableEq ρ']
    (Q : CSSCode ρ ρ' ι) {d w : ℕ} (hd : Q.DistanceAtLeast d)
    (hrowX : ∀ r, (univ.filter fun i => Q.HX r i ≠ 0).card ≤ w)
    (hrowZ : ∀ r, (univ.filter fun i => Q.HZ r i ≠ 0).card ≤ w)
    {DX : (Fin (T + 1) → ρ' → ZMod 2) → Loc ι ρ' T → ZMod 2}
    (hDX : IsMinWeightHistoryDecoder Q.HZ DX)
    {DZ : (Fin (T + 1) → ρ → ZMod 2) → Loc ι ρ T → ZMod 2}
    (hDZ : IsMinWeightHistoryDecoder Q.HX DZ)
    {μ : Measure Ω} {fail : Loc ι (ρ ⊕ ρ') T → Set Ω} {p : ℝ≥0} (hloc : LocalStoch μ fail p)
    (hp : (p : ℝ) < rowThreshold (w + 2))
    {hX : Ω → Loc ι ρ' T → ZMod 2} {hZ : Ω → Loc ι ρ T → ZMod 2}
    (hXq : ∀ ω y, hX ω (.inl y) ≠ 0 → ω ∈ fail (.inl y))
    (hXf : ∀ ω t r, hX ω (.inr (t, r)) ≠ 0 → ω ∈ fail (.inr (t, .inr r)))
    (hZq : ∀ ω y, hZ ω (.inl y) ≠ 0 → ω ∈ fail (.inl y))
    (hZf : ∀ ω t r, hZ ω (.inr (t, r)) ≠ 0 → ω ∈ fail (.inr (t, .inl r))) :
    μ {ω | Q.RepeatedFailure DX DZ (hX ω) (hZ ω)} ≤
      ENNReal.ofReal ((2 * Fintype.card ι * (T + 1) +
          (Fintype.card ρ + Fintype.card ρ') * T) / ((w : ℝ) + 1) *
        (((p : ℝ) / rowThreshold (w + 2)) ^ ((d : ℝ) / 2) /
          (1 - √(p / rowThreshold (w + 2))))) := by
  have hw : 2 ≤ w + 2 := by omega
  refine (Q.measure_repeated_failure_le_rowWeight_div hd.max_one (le_max_right d 1) hrowX hrowZ
    hDX hDZ hloc hp hXq hXf hZq hZf).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← sqrt_div_rowThreshold_pow_eq_rpow hw p (max d 1),
    ← sqrt_div_rowThreshold_pow_eq_rpow hw p d]
  exact div_max_mul_geom_le (by positivity) (by positivity) (by positivity)
    (sqrt_div_rowThreshold_lt_one hw hp) d

end Repeated

/-! ### The toric code -/

namespace ToricCode

/-- Checks of weight four, one perfect measurement: the rate is `1/36`, more than
20 times the rate `clusterThreshold 5` of `toric_measure_failure_le`. Both are
rates proved sufficient. -/
theorem rowThreshold_four :
    rowThreshold 4 = 1 / 36 ∧ 20 * clusterThreshold 5 < rowThreshold 4 := by
  have h : rowThreshold 4 = 1 / 36 := by norm_num [rowThreshold]
  refine ⟨h, ?_⟩
  have := clusterThreshold_five_bounds.2
  rw [h]; norm_num at this ⊢; linarith

/-- Checks of weight four, repeated measurement: the rate is `1/100`, more than 23
times the rate `clusterThreshold 9` of `toric_measure_repeated_failure_le`. Both
are rates proved sufficient. -/
theorem rowThreshold_six :
    rowThreshold 6 = 1 / 100 ∧ 23 * clusterThreshold 9 < rowThreshold 6 := by
  have h : rowThreshold 6 = 1 / 100 := by norm_num [rowThreshold]
  refine ⟨h, ?_⟩
  have := clusterThreshold_nine_bounds.2
  rw [h]; norm_num at this ⊢; linarith

/-- **Toric code, one perfect measurement.** Local stochastic noise at rate
`p < p₀ = 1/36` on the `2L²` edges and separate minimum-weight decoding of the two
error types give a wrong outcome with probability at most
`(4/3) L (p/p₀)^(L/2) / (1 - (p/p₀)^(1/2))`. The event `fail i` covers `X` and
`Z` errors on edge `i` together. -/
theorem toric_measure_failure_le_rowWeight_div (L : ℕ) [NeZero L]
    {DX DZ : (Site L → ZMod 2) → Edge L → ZMod 2}
    (hDX : IsMinWeightDecoder (code L).HZ DX) (hDZ : IsMinWeightDecoder (code L).HX DZ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {fail : Edge L → Set Ω} {p : ℝ≥0}
    (hloc : LocalStoch μ fail p) (hp : (p : ℝ) < rowThreshold 4)
    {eX eZ : Ω → Edge L → ZMod 2} (heX : ∀ ω i, eX ω i ≠ 0 → ω ∈ fail i)
    (heZ : ∀ ω i, eZ ω i ≠ 0 → ω ∈ fail i) :
    μ {ω | (code L).LogicalFailure DX DZ (eX ω) (eZ ω)} ≤
      ENNReal.ofReal (4 / 3 * (L : ℝ) *
        (((p : ℝ) / rowThreshold 4) ^ ((L : ℝ) / 2) / (1 - √(p / rowThreshold 4)))) := by
  refine ((code L).measure_failure_le_rowWeight_div (d := L) (w := 4) (distanceAtLeast L)
    NeZero.one_le (by norm_num) starMatrix_row_card faceMatrix_row_card hDX hDZ hloc hp heX
    heZ).trans_eq ?_
  have hcard : (Fintype.card (Edge L) : ℝ) = 2 * (L : ℝ) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool]
    push_cast; ring
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hpre : 2 * (2 * (L : ℝ) ^ 2) / (L * (((4 : ℕ) : ℝ) - 1)) = 4 / 3 * L := by
    push_cast; field_simp; norm_num
  rw [hcard, hpre]

/-- The square of the side length is at least the side length. -/
private theorem side_le_sq (L : ℕ) [NeZero L] : (L : ℝ) ≤ (L : ℝ) ^ 2 :=
  le_self_pow₀ (by exact_mod_cast NeZero.one_le) two_ne_zero

/-- **Toric code, one perfect measurement.** Local stochastic noise at rate
`p < p₀ = 1/36` on the `2L²` edges and separate minimum-weight decoding of the two
error types give a wrong outcome with probability at most
`(4/3) L² (p/p₀)^(L/2) / (1 - (p/p₀)^(1/2))`. The event `fail i` covers `X` and
`Z` errors on edge `i` together. `toric_measure_failure_le_rowWeight_div` has `L` in
place of `L²`. -/
theorem toric_measure_failure_le_rowWeight (L : ℕ) [NeZero L]
    {DX DZ : (Site L → ZMod 2) → Edge L → ZMod 2}
    (hDX : IsMinWeightDecoder (code L).HZ DX) (hDZ : IsMinWeightDecoder (code L).HX DZ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {fail : Edge L → Set Ω} {p : ℝ≥0}
    (hloc : LocalStoch μ fail p) (hp : (p : ℝ) < rowThreshold 4)
    {eX eZ : Ω → Edge L → ZMod 2} (heX : ∀ ω i, eX ω i ≠ 0 → ω ∈ fail i)
    (heZ : ∀ ω i, eZ ω i ≠ 0 → ω ∈ fail i) :
    μ {ω | (code L).LogicalFailure DX DZ (eX ω) (eZ ω)} ≤
      ENNReal.ofReal (4 / 3 * (L : ℝ) ^ 2 *
        (((p : ℝ) / rowThreshold 4) ^ ((L : ℝ) / 2) / (1 - √(p / rowThreshold 4)))) := by
  refine (toric_measure_failure_le_rowWeight_div L hDX hDZ hloc hp heX heZ).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have h1 := sqrt_div_rowThreshold_lt_one (by norm_num) hp
  have h2 : 0 ≤ (p : ℝ) / rowThreshold 4 := div_nonneg p.coe_nonneg
    (rowThreshold_pos (by norm_num)).le
  exact mul_le_mul_of_nonneg_right (by linarith [side_le_sq L])
    (div_nonneg (by positivity) (by linarith))

/-- **Vanishing failure probability below `1/36`.** For each `p < 1/36` and each
`ε > 0`, every sufficiently large torus fails with probability at most `ε`, for
all local stochastic noise at rate `p` and all minimum-weight decoders, with one
perfect measurement. -/
theorem exists_forall_toric_failure_le_rowWeight {p : ℝ≥0} (hp : (p : ℝ) < rowThreshold 4)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ {DX DZ : (Site L → ZMod 2) → Edge L → ZMod 2},
        IsMinWeightDecoder (code L).HZ DX → IsMinWeightDecoder (code L).HX DZ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {fail : Edge L → Set Ω},
        LocalStoch μ fail p →
      ∀ {eX eZ : Ω → Edge L → ZMod 2}, (∀ ω i, eX ω i ≠ 0 → ω ∈ fail i) →
        (∀ ω i, eZ ω i ≠ 0 → ω ∈ fail i) →
        μ {ω | (code L).LogicalFailure DX DZ (eX ω) (eZ ω)} ≤ ENNReal.ofReal ε := by
  have hx1 := sqrt_div_rowThreshold_lt_one (by norm_num) hp
  set x := √((p : ℝ) / rowThreshold 4) with hx
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hlim : Filter.Tendsto (fun L : ℕ => 4 / 3 / (1 - x) * ((L : ℝ) ^ 2 * x ^ L))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 2 hx0 hx1).const_mul (4 / 3 / (1 - x))
  obtain ⟨L₀, hL₀⟩ := (hlim.eventually_le_const hε).exists_forall_of_atTop
  refine ⟨L₀, fun L _ hL DX DZ hDX hDZ Ω _ μ fail hloc eX eZ heX heZ =>
    (toric_measure_failure_le_rowWeight L hDX hDZ hloc hp heX heZ).trans
      (ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (hL₀ L hL)))⟩
  rw [← sqrt_div_rowThreshold_pow_eq_rpow (by norm_num), ← hx]
  ring

/-- **Toric code with repeated faulty measurement.** `T` faulty rounds and a
perfect one on the `L × L` torus, with local stochastic noise at rate
`p < p₀ = 1/100` on qubits and measured bits, give a wrong outcome with
probability at most `(2/5) (3T + 2) L (p/p₀)^(L/2) / (1 - (p/p₀)^(1/2))`. One
event per edge and round covers `X` and `Z` errors together. -/
theorem toric_measure_repeated_failure_le_rowWeight_div (L : ℕ) [NeZero L] {T : ℕ}
    {DX DZ : (Fin (T + 1) → Site L → ZMod 2) → Loc (Edge L) (Site L) T → ZMod 2}
    (hDX : IsMinWeightHistoryDecoder (code L).HZ DX)
    (hDZ : IsMinWeightHistoryDecoder (code L).HX DZ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {fail : Loc (Edge L) (Site L ⊕ Site L) T → Set Ω} {p : ℝ≥0}
    (hloc : LocalStoch μ fail p) (hp : (p : ℝ) < rowThreshold 6)
    {hX hZ : Ω → Loc (Edge L) (Site L) T → ZMod 2}
    (hXq : ∀ ω y, hX ω (.inl y) ≠ 0 → ω ∈ fail (.inl y))
    (hXf : ∀ ω t r, hX ω (.inr (t, r)) ≠ 0 → ω ∈ fail (.inr (t, .inr r)))
    (hZq : ∀ ω y, hZ ω (.inl y) ≠ 0 → ω ∈ fail (.inl y))
    (hZf : ∀ ω t r, hZ ω (.inr (t, r)) ≠ 0 → ω ∈ fail (.inr (t, .inl r))) :
    μ {ω | (code L).RepeatedFailure DX DZ (hX ω) (hZ ω)} ≤
      ENNReal.ofReal (2 / 5 * (3 * T + 2) * (L : ℝ) *
        (((p : ℝ) / rowThreshold 6) ^ ((L : ℝ) / 2) / (1 - √(p / rowThreshold 6)))) := by
  refine ((code L).measure_repeated_failure_le_rowWeight_div (d := L) (w := 4)
    (distanceAtLeast L) NeZero.one_le starMatrix_row_card faceMatrix_row_card hDX hDZ hloc hp
    hXq hXf hZq hZf).trans_eq ?_
  have h1 : (Fintype.card (Edge L) : ℝ) = 2 * (L : ℝ) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool]
    push_cast; ring
  have h2 : (Fintype.card (Site L) : ℝ) = (L : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card]
    push_cast; ring
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hpre : (2 * (2 * (L : ℝ) ^ 2) * (T + 1) + ((L : ℝ) ^ 2 + (L : ℝ) ^ 2) * T) /
      (L * (((4 : ℕ) : ℝ) + 1)) = 2 / 5 * (3 * T + 2) * L := by
    push_cast; field_simp; ring
  rw [h1, h2, hpre]

/-- **Toric code with repeated faulty measurement.** `T` faulty rounds and a
perfect one on the `L × L` torus, with local stochastic noise at rate
`p < p₀ = 1/100` on qubits and measured bits, give a wrong outcome with
probability at most `(2/5) (3T + 2) L² (p/p₀)^(L/2) / (1 - (p/p₀)^(1/2))`. One
event per edge and round covers `X` and `Z` errors together.
`toric_measure_repeated_failure_le_rowWeight_div` has `L` in place of `L²`. -/
theorem toric_measure_repeated_failure_le_rowWeight (L : ℕ) [NeZero L] {T : ℕ}
    {DX DZ : (Fin (T + 1) → Site L → ZMod 2) → Loc (Edge L) (Site L) T → ZMod 2}
    (hDX : IsMinWeightHistoryDecoder (code L).HZ DX)
    (hDZ : IsMinWeightHistoryDecoder (code L).HX DZ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {fail : Loc (Edge L) (Site L ⊕ Site L) T → Set Ω} {p : ℝ≥0}
    (hloc : LocalStoch μ fail p) (hp : (p : ℝ) < rowThreshold 6)
    {hX hZ : Ω → Loc (Edge L) (Site L) T → ZMod 2}
    (hXq : ∀ ω y, hX ω (.inl y) ≠ 0 → ω ∈ fail (.inl y))
    (hXf : ∀ ω t r, hX ω (.inr (t, r)) ≠ 0 → ω ∈ fail (.inr (t, .inr r)))
    (hZq : ∀ ω y, hZ ω (.inl y) ≠ 0 → ω ∈ fail (.inl y))
    (hZf : ∀ ω t r, hZ ω (.inr (t, r)) ≠ 0 → ω ∈ fail (.inr (t, .inl r))) :
    μ {ω | (code L).RepeatedFailure DX DZ (hX ω) (hZ ω)} ≤
      ENNReal.ofReal (2 / 5 * (3 * T + 2) * (L : ℝ) ^ 2 *
        (((p : ℝ) / rowThreshold 6) ^ ((L : ℝ) / 2) / (1 - √(p / rowThreshold 6)))) := by
  refine (toric_measure_repeated_failure_le_rowWeight_div L hDX hDZ hloc hp hXq hXf hZq hZf).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have h1 := sqrt_div_rowThreshold_lt_one (by norm_num) hp
  have h2 : 0 ≤ (p : ℝ) / rowThreshold 6 := div_nonneg p.coe_nonneg
    (rowThreshold_pos (by norm_num)).le
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (side_le_sq L) (by positivity))
    (div_nonneg (by positivity) (by linarith))

/-- **Exponentially long storage below `1/100`.** Let `p₀ = 1/100` and let `b ≥ 1`
satisfy `b (p/p₀)^(1/2) < 1`, which implies `p < p₀`. For each `ε > 0` every
sufficiently large torus survives any number `T ≤ b^L` of faulty rounds with
failure probability at most `ε`, for all local stochastic noise at rate `p` on
qubits and measured bits and all minimum-weight decoders. -/
theorem exists_forall_toric_repeated_failure_le_of_mul_sqrt_lt_one {p : ℝ≥0}
    {b : ℝ} (hb : 1 ≤ b)
    (hbp : b * √((p : ℝ) / rowThreshold 6) < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ T : ℕ, (T : ℝ) ≤ b ^ L →
      ∀ {DX DZ : (Fin (T + 1) → Site L → ZMod 2) → Loc (Edge L) (Site L) T → ZMod 2},
        IsMinWeightHistoryDecoder (code L).HZ DX → IsMinWeightHistoryDecoder (code L).HX DZ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
        {fail : Loc (Edge L) (Site L ⊕ Site L) T → Set Ω}, LocalStoch μ fail p →
      ∀ {hX hZ : Ω → Loc (Edge L) (Site L) T → ZMod 2},
        (∀ ω y, hX ω (.inl y) ≠ 0 → ω ∈ fail (.inl y)) →
        (∀ ω t r, hX ω (.inr (t, r)) ≠ 0 → ω ∈ fail (.inr (t, .inr r))) →
        (∀ ω y, hZ ω (.inl y) ≠ 0 → ω ∈ fail (.inl y)) →
        (∀ ω t r, hZ ω (.inr (t, r)) ≠ 0 → ω ∈ fail (.inr (t, .inl r))) →
        μ {ω | (code L).RepeatedFailure DX DZ (hX ω) (hZ ω)} ≤ ENNReal.ofReal ε := by
  have hx1 : √((p : ℝ) / rowThreshold 6) < 1 :=
    (le_mul_of_one_le_left (Real.sqrt_nonneg _) hb).trans_lt hbp
  have hp : (p : ℝ) < rowThreshold 6 := by
    rwa [Real.sqrt_lt' one_pos, one_pow, div_lt_one (rowThreshold_pos (by norm_num))] at hx1
  set x := √((p : ℝ) / rowThreshold 6) with hx
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hbx0 : 0 ≤ b * x := mul_nonneg (by linarith) hx0
  have hlim : Filter.Tendsto (fun L : ℕ => 2 / (1 - x) * ((L : ℝ) ^ 2 * (b * x) ^ L))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 2 hbx0 hbp).const_mul (2 / (1 - x))
  obtain ⟨L₀, hL₀⟩ := (hlim.eventually_le_const hε).exists_forall_of_atTop
  refine ⟨L₀, fun L _ hL T hT DX DZ hDX hDZ Ω _ μ fail hloc hX hZ h1 h2 h3 h4 =>
    (toric_measure_repeated_failure_le_rowWeight L hDX hDZ hloc hp h1 h2 h3 h4).trans
      (ENNReal.ofReal_le_ofReal (le_trans ?_ (hL₀ L hL)))⟩
  rw [← sqrt_div_rowThreshold_pow_eq_rpow (by norm_num), ← hx, mul_pow]
  have h5 : 1 ≤ b ^ L := one_le_pow₀ hb
  have h6 : (3 * (T : ℝ) + 2) ≤ 5 * b ^ L := by linarith
  have h7 : 0 ≤ (L : ℝ) ^ 2 * (x ^ L / (1 - x)) :=
    mul_nonneg (by positivity) (div_nonneg (by positivity) (by linarith))
  calc 2 / 5 * (3 * (T : ℝ) + 2) * (L : ℝ) ^ 2 * (x ^ L / (1 - x))
      = 2 / 5 * ((3 * (T : ℝ) + 2) * ((L : ℝ) ^ 2 * (x ^ L / (1 - x)))) := by ring
    _ ≤ 2 / 5 * (5 * b ^ L * ((L : ℝ) ^ 2 * (x ^ L / (1 - x)))) := by gcongr
    _ = _ := by ring

/-- **Exponentially long storage below `1/100`.** Let `p < p₀ = 1/100` and let
`b ≥ 1` satisfy `b (p/p₀)^(1/2) < 1`. For each `ε > 0` every sufficiently large
torus survives any number `T ≤ b^L` of faulty rounds with failure probability at
most `ε`, for all local stochastic noise at rate `p` on qubits and measured bits
and all minimum-weight decoders. The hypothesis `hp` follows from the other two and
is not used: see `exists_forall_toric_repeated_failure_le_of_mul_sqrt_lt_one`. -/
theorem exists_forall_toric_repeated_failure_le_rowWeight {p : ℝ≥0}
    (hp : (p : ℝ) < rowThreshold 6) {b : ℝ} (hb : 1 ≤ b)
    (hbp : b * √((p : ℝ) / rowThreshold 6) < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ T : ℕ, (T : ℝ) ≤ b ^ L →
      ∀ {DX DZ : (Fin (T + 1) → Site L → ZMod 2) → Loc (Edge L) (Site L) T → ZMod 2},
        IsMinWeightHistoryDecoder (code L).HZ DX → IsMinWeightHistoryDecoder (code L).HX DZ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
        {fail : Loc (Edge L) (Site L ⊕ Site L) T → Set Ω}, LocalStoch μ fail p →
      ∀ {hX hZ : Ω → Loc (Edge L) (Site L) T → ZMod 2},
        (∀ ω y, hX ω (.inl y) ≠ 0 → ω ∈ fail (.inl y)) →
        (∀ ω t r, hX ω (.inr (t, r)) ≠ 0 → ω ∈ fail (.inr (t, .inr r))) →
        (∀ ω y, hZ ω (.inl y) ≠ 0 → ω ∈ fail (.inl y)) →
        (∀ ω t r, hZ ω (.inr (t, r)) ≠ 0 → ω ∈ fail (.inr (t, .inl r))) →
        μ {ω | (code L).RepeatedFailure DX DZ (hX ω) (hZ ω)} ≤ ENNReal.ofReal ε :=
  have _ := hp
  exists_forall_toric_repeated_failure_le_of_mul_sqrt_lt_one hb hbp hε

end ToricCode

end SKEFTHawking.FaultTolerance
