/-
A noise threshold for CSS codes with bounded check and qubit degree.

Setting. Qubits suffer local stochastic noise at rate `p`: every finite set
`R` of qubits is faulty with probability at most `p ^ R.card`, with no
independence assumed. The syndrome is measured perfectly, once. Each of the
two check matrices is decoded separately by a minimum-weight decoder.

Result. If every qubit shares a check with at most `Δ = k + 1` others, `k ≥ 1`,
then below `p₀ = 1 / (2ek)²` a code on `n` qubits whose nontrivial zero-syndrome
vectors have weight at least `d` fails with probability at most
`(n / k) (p / p₀)^(d/2) / (1 - (p / p₀)^(1/2))` per check matrix
(`measure_decodingFailure_le`), and at most twice that for both together
(`CSSCode.measure_failure_le`).

This is a CSS version, with separate decoding of the two types, of Gottesman's
theorem for low-density parity-check stabilizer codes under local stochastic
noise (arXiv:1310.2984), whose proof gives `p₀ = 1/(2eΔ)²` for minimum-weight
decoding. The cluster argument goes back to Kovalev and Pryadko
(arXiv:1208.2317), who treat independent noise and already have a constant with
`Δ - 1` in place of `Δ`; here it holds for local stochastic noise. A wrong
outcome needs a connected set of `m ≥ d` qubits with errors on at least half of
them. There are at most `n (ek)^m / k` such sets and at most `2^m` choices of
the half.

The union bound over these sets is `LocalStoch.measure_le_of_count_div`, which counts
every set once and so gains a factor `1/d`. For `d ≥ 1` the two bounds above hold with
this factor (`measure_decodingFailure_le_div`, `CSSCode.measure_failure_le_div`); the
versions without it also cover `d = 0`.

`localStoch_of_iIndepSet`: independent failures of probability at most `p` are
an instance of the noise model.

Repeated faulty syndrome measurement is in `RepeatedMeasurementThreshold`. Not
covered: circuit-level noise, efficient decoding. The constant is not optimized.
-/

import SKEFTHawking.FaultTolerance.MinWeightClusters
import SKEFTHawking.FaultTolerance.LocalStochastic

namespace SKEFTHawking.FaultTolerance

open Finset Matrix MeasureTheory
open scoped ENNReal NNReal

variable {ι ρ ρ' : Type*} [Fintype ι] [DecidableEq ι]

/-- Checks of weight at most `w` and qubits in at most `c` checks give a qubit
graph of degree at most `c (w - 1)`. -/
theorem degree_qubitGraph_le [Fintype ρ] {H : Matrix ρ ι (ZMod 2)}
    [DecidableRel (qubitGraph H).Adj] {w c : ℕ}
    (hrow : ∀ r, (univ.filter fun i => H r i ≠ 0).card ≤ w)
    (hcol : ∀ i, (univ.filter fun r => H r i ≠ 0).card ≤ c) (i : ι) :
    (qubitGraph H).degree i ≤ c * (w - 1) := by
  classical
  have hsub : (qubitGraph H).neighborFinset i ⊆
      (univ.filter fun r => H r i ≠ 0).biUnion
        fun r => (univ.filter fun j => H r j ≠ 0).erase i := by
    intro j hj
    obtain ⟨hne, r, h1, h2⟩ := (SimpleGraph.mem_neighborFinset _ _ _).1 hj
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_erase]
    exact ⟨r, h1, hne.symm, h2⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ (w - 1) fun r hr => ?_).trans
    (Nat.mul_le_mul_right _ (hcol i)))
  rw [card_erase_of_mem (by simpa using hr)]
  exact Nat.sub_le_sub_right (hrow r) 1

/-- The rate `1 / (2ek)²`: a threshold for qubit graphs of degree at most `k + 1`. -/
noncomputable def clusterThreshold (k : ℕ) : ℝ := 1 / (2 * Real.exp 1 * k) ^ 2

theorem clusterThreshold_pos {k : ℕ} (hk : 1 ≤ k) : 0 < clusterThreshold k := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  unfold clusterThreshold; positivity

/-- `√(p / p₀) = 2ek√p`. -/
theorem sqrt_div_clusterThreshold (k : ℕ) (p : ℝ) :
    √(p / clusterThreshold k) = 2 * Real.exp 1 * k * √p := by
  rw [clusterThreshold, div_div_eq_mul_div, div_one, mul_comm,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

variable {Ω : Type*} [MeasurableSpace Ω]

omit [Fintype ι] [DecidableEq ι] in
/-- Independent failures, each of probability at most `p`, are local stochastic
noise at rate `p`. -/
theorem localStoch_of_iIndepSet {μ : Measure Ω} {fail : ι → Set Ω} {p : ℝ≥0∞}
    (hind : ProbabilityTheory.iIndepSet fail μ) (hp : ∀ i, μ (fail i) ≤ p) :
    LocalStoch μ fail p := fun R => by
  rw [hind.meas_biInter]
  exact prod_le_pow_card _ _ _ fun i _ => hp i

omit [Fintype ι] [DecidableEq ι] in
/-- The probability that some half of a set of `m` qubits is faulty. -/
theorem LocalStoch.measure_half_le {μ : Measure Ω} {fail : ι → Set Ω} {p : ℝ≥0∞}
    (h : LocalStoch μ fail p) (K : Finset ι) :
    μ (⋃ R ∈ K.powersetCard ((K.card + 1) / 2), ⋂ i ∈ R, fail i) ≤
      (2 : ℝ≥0∞) ^ K.card * p ^ ((K.card + 1) / 2) := by
  calc _ ≤ ∑ R ∈ K.powersetCard ((K.card + 1) / 2), μ (⋂ i ∈ R, fail i) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _R ∈ K.powersetCard ((K.card + 1) / 2), p ^ ((K.card + 1) / 2) :=
        sum_le_sum fun R hR => (h R).trans_eq (by rw [(mem_powersetCard.1 hR).2])
    _ = ((K.card.choose ((K.card + 1) / 2) : ℕ) : ℝ≥0∞) * p ^ ((K.card + 1) / 2) := by
        rw [sum_const, card_powersetCard, nsmul_eq_mul]
    _ ≤ _ := by
        gcongr
        exact_mod_cast Nat.choose_le_two_pow _ _

/-- The contribution of the sets of size `m`, if there are at most `N` of them
and `q N ≤ n a ^ m`. -/
private theorem count_term_le {N m : ℕ} {a q n : ℝ} (hq : 0 < q) (hN : q * N ≤ n * a ^ m)
    {p : ℝ≥0} (hp : p ≤ 1) :
    (N : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ m * (p : ℝ≥0∞) ^ ((m + 1) / 2)) ≤
      ENNReal.ofReal (n / q * (2 * a * √(p : ℝ)) ^ m) := by
  have hs0 : 0 ≤ √(p : ℝ) := Real.sqrt_nonneg _
  have hs1 : √(p : ℝ) ≤ 1 := Real.sqrt_le_one.2 (by exact_mod_cast hp)
  have h2 : (p : ℝ) ^ ((m + 1) / 2) ≤ √(p : ℝ) ^ m := by
    calc (p : ℝ) ^ ((m + 1) / 2) = √(p : ℝ) ^ (2 * ((m + 1) / 2)) := by
          rw [pow_mul, Real.sq_sqrt p.coe_nonneg]
      _ ≤ √(p : ℝ) ^ m := pow_le_pow_of_le_one hs0 hs1 (by omega)
  have hreal : (N : ℝ) * (2 ^ m * (p : ℝ) ^ ((m + 1) / 2)) ≤
      n / q * (2 * a * √(p : ℝ)) ^ m := by
    have h3 : 0 ≤ n * a ^ m := (by positivity : 0 ≤ q * N).trans hN
    rw [div_mul_eq_mul_div, le_div_iff₀ hq]
    calc _ = (q * N) * (2 ^ m * (p : ℝ) ^ ((m + 1) / 2)) := by ring
      _ ≤ n * a ^ m * (2 ^ m * √(p : ℝ) ^ m) := by gcongr
      _ = _ := by rw [mul_pow, mul_pow]; ring
  calc _ = ENNReal.ofReal ((N : ℝ) * (2 ^ m * (p : ℝ) ^ ((m + 1) / 2))) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow p.coe_nonneg,
          ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal]
        norm_num
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

/-- **Union bound over half-faulty sets, each set counted once.** Suppose every
outcome in `B` comes with a set `K` of at least `d ≥ 1` locations that has the
property `P` and is at least half faulty. If at most `N m` sets of size `m` with the
property `P` contain a given location, and `q N m ≤ a ^ m`, then local stochastic
noise at rate `p` with `x = 2a√p < 1` gives `B` probability at most
`(n/(d q)) x^d / (1 - x)`. A set of size `m` contains `m` locations, so there are at
most `n N m / m` sets of size `m`, and `m ≥ d`. -/
theorem LocalStoch.measure_le_of_count_div {P : Finset ι → Prop} {N : ℕ → ℕ} {a q : ℝ}
    (hq : 0 < q) (ha : 1 ≤ a) (hN : ∀ m, 1 ≤ m → q * N m ≤ a ^ m)
    (hcount : ∀ (v : ι) (m : ℕ) (𝒮 : Finset (Finset ι)),
      (∀ K ∈ 𝒮, v ∈ K ∧ K.card = m ∧ P K) → 𝒮.card ≤ N m)
    {μ : Measure Ω} {fail : ι → Set Ω} {p : ℝ≥0} (hloc : LocalStoch μ fail p)
    (hp : 2 * a * √(p : ℝ) < 1) {B : Set Ω} {d : ℕ} (hd : 1 ≤ d)
    (hB : ∀ ω ∈ B, ∃ K F : Finset ι, P K ∧ d ≤ K.card ∧
      K.card ≤ 2 * (F ∩ K).card ∧ ∀ i ∈ F, ω ∈ fail i) :
    μ B ≤ ENNReal.ofReal (Fintype.card ι / (d * q) *
      ((2 * a * √(p : ℝ)) ^ d / (1 - 2 * a * √(p : ℝ)))) := by
  classical
  have hs0 : 0 ≤ √(p : ℝ) := Real.sqrt_nonneg _
  have hp1 : p ≤ 1 := by
    have h1 : √(p : ℝ) ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right ha hs0]
    exact_mod_cast Real.sqrt_le_one.1 h1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set x := 2 * a * √(p : ℝ) with hx
  have hx0 : 0 ≤ x := by positivity
  let fam : ℕ → Finset (Finset ι) := fun m => univ.filter fun K => K.card = m ∧ P K
  let bad : Finset ι → Set Ω := fun K =>
    ⋃ R ∈ K.powersetCard ((K.card + 1) / 2), ⋂ i ∈ R, fail i
  let I : Finset ℕ := Ico d (Fintype.card ι + 1)
  have hsub : B ⊆ ⋃ m ∈ I, ⋃ K ∈ fam m, bad K := by
    intro ω hω
    obtain ⟨K, F, hPK, hdK, hhalf, hF⟩ := hB ω hω
    obtain ⟨R, hRK, hR⟩ := exists_subset_card_eq
      (show (K.card + 1) / 2 ≤ (F ∩ K).card by omega)
    simp only [bad, Set.mem_iUnion]
    refine ⟨K.card, ?_, K, by simp [fam, hPK], R, ?_, ?_⟩
    · have := card_le_univ K
      simp only [I, mem_Ico]; omega
    · exact mem_powersetCard.2 ⟨hRK.trans inter_subset_right, hR⟩
    · simp only [Set.mem_iInter]
      exact fun i hi => hF i (mem_inter.1 (hRK hi)).1
  -- each set of size `m` is counted once for each of its `m` elements
  have hdouble : ∀ m, (fam m).card * m ≤ Fintype.card ι * N m := fun m => by
    have h := sum_card_le (B := fam m) (n := N m) fun v => hcount v m _ fun K hK =>
      ⟨(mem_filter.1 hK).2, (mem_filter.1 (mem_filter.1 hK).1).2⟩
    rwa [sum_congr rfl fun K hK => (mem_filter.1 hK).2.1, sum_const, smul_eq_mul] at h
  have hfam : ∀ m ∈ I, d * q * (fam m).card ≤ Fintype.card ι * a ^ m := fun m hm => by
    have hdm : d ≤ m := (mem_Ico.1 hm).1
    have h1 : ((fam m).card : ℝ) * m ≤ Fintype.card ι * N m := by exact_mod_cast hdouble m
    have h2 : (d : ℝ) ≤ m := by exact_mod_cast hdm
    calc (d : ℝ) * q * (fam m).card ≤ m * q * (fam m).card := by gcongr
      _ = q * ((fam m).card * m) := by ring
      _ ≤ q * (Fintype.card ι * N m) := by gcongr
      _ = Fintype.card ι * (q * N m) := by ring
      _ ≤ Fintype.card ι * a ^ m := by gcongr; exact hN m (hd.trans hdm)
  have hterm : ∀ m ∈ I, μ (⋃ K ∈ fam m, bad K) ≤
      ENNReal.ofReal (Fintype.card ι / (d * q) * x ^ m) := by
    intro m hm
    calc _ ≤ ∑ K ∈ fam m, μ (bad K) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _K ∈ fam m, (2 : ℝ≥0∞) ^ m * (p : ℝ≥0∞) ^ ((m + 1) / 2) :=
          sum_le_sum fun K hK => by
            have hcard : K.card = m := (mem_filter.1 hK).2.1
            have := hloc.measure_half_le K
            simpa only [bad, hcard] using this
      _ = ((fam m).card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ m * (p : ℝ≥0∞) ^ ((m + 1) / 2)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := count_term_le (by positivity) (hfam m hm) hp1
  calc μ B ≤ ∑ m ∈ I, μ (⋃ K ∈ fam m, bad K) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ m ∈ I, ENNReal.ofReal (Fintype.card ι / (d * q) * x ^ m) := sum_le_sum hterm
    _ = ENNReal.ofReal (Fintype.card ι / (d * q) * ∑ m ∈ I, x ^ m) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun m _ => by positivity, mul_sum]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by gcongr; exact geom_sum_Ico_le_of_lt_one hx0 hp)

/-- The bound with the factor `1/d` implies the bound without it. At `d = 0` the
sharper bound is used with `1` in place of `d`. -/
theorem div_max_mul_geom_le {n q x : ℝ} (hn : 0 ≤ n) (hq : 0 < q) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (d : ℕ) :
    n / ((max d 1 : ℕ) * q) * (x ^ max d 1 / (1 - x)) ≤ n / q * (x ^ d / (1 - x)) := by
  have h1 : (1 : ℝ) ≤ (max d 1 : ℕ) := by exact_mod_cast le_max_right d 1
  have h2 : 0 < 1 - x := sub_pos.2 hx1
  have h3 : x ^ max d 1 ≤ x ^ d := pow_le_pow_of_le_one hx0 hx1.le (le_max_left d 1)
  have h4 : q ≤ (max d 1 : ℕ) * q := le_mul_of_one_le_left hq.le h1
  gcongr

/-- **Union bound over half-faulty sets.** Suppose every outcome in `B` comes with
a nonempty set `K` of at least `d` locations that has the property `P` and is at
least half faulty. If at most `N m` sets of size `m` with the property `P` contain
a given location, and `q N m ≤ a ^ m`, then local stochastic noise at rate `p` with
`x = 2a√p < 1` gives `B` probability at most `(n/q) x^d / (1 - x)`. For `d ≥ 1` the
bound of `LocalStoch.measure_le_of_count_div` is smaller by the factor `d`. -/
theorem LocalStoch.measure_le_of_count {P : Finset ι → Prop} {N : ℕ → ℕ} {a q : ℝ}
    (hq : 0 < q) (ha : 1 ≤ a) (hN : ∀ m, 1 ≤ m → q * N m ≤ a ^ m)
    (hcount : ∀ (v : ι) (m : ℕ) (𝒮 : Finset (Finset ι)),
      (∀ K ∈ 𝒮, v ∈ K ∧ K.card = m ∧ P K) → 𝒮.card ≤ N m)
    {μ : Measure Ω} {fail : ι → Set Ω} {p : ℝ≥0} (hloc : LocalStoch μ fail p)
    (hp : 2 * a * √(p : ℝ) < 1) {B : Set Ω} {d : ℕ}
    (hB : ∀ ω ∈ B, ∃ K F : Finset ι, P K ∧ K.Nonempty ∧ d ≤ K.card ∧
      K.card ≤ 2 * (F ∩ K).card ∧ ∀ i ∈ F, ω ∈ fail i) :
    μ B ≤ ENNReal.ofReal (Fintype.card ι / q *
      ((2 * a * √(p : ℝ)) ^ d / (1 - 2 * a * √(p : ℝ)))) := by
  refine (hloc.measure_le_of_count_div hq ha hN hcount hp (le_max_right d 1) fun ω hω => ?_).trans
    (ENNReal.ofReal_le_ofReal
      (div_max_mul_geom_le (Nat.cast_nonneg _) hq (by positivity) hp d))
  obtain ⟨K, F, hPK, hne, hdK, hhalf, hF⟩ := hB ω hω
  exact ⟨K, F, hPK, max_le hdK (card_pos.2 hne), hhalf, hF⟩

/-- **Threshold for one check matrix.** Let the qubit graph of `H` have degree
at most `k + 1`, and let every zero-syndrome vector outside `W` have weight at
least `d`. If the errors `e ω` are supported on qubits that fail with local
stochastic noise at rate `p < p₀ = 1/(2ek)²`, then minimum-weight decoding
leaves a residual outside `W` with probability at most
`(n/k) (p/p₀)^(d/2) / (1 - (p/p₀)^(1/2))`. -/
theorem measure_decodingFailure_le {H : Matrix ρ ι (ZMod 2)} [DecidableRel (qubitGraph H).Adj]
    {W : Submodule (ZMod 2) (ι → ZMod 2)} {d k : ℕ} (hk : 1 ≤ k)
    (hdeg : ∀ i, (qubitGraph H).degree i ≤ k + 1)
    (hd : ∀ c : ι → ZMod 2, H *ᵥ c = 0 → c ∉ W → d ≤ (binSupp c).card)
    {D : (ρ → ZMod 2) → ι → ZMod 2} (hD : IsMinWeightDecoder H D)
    {μ : Measure Ω} {fail : ι → Set Ω} {p : ℝ≥0} (hloc : LocalStoch μ fail p)
    (hp : (p : ℝ) < clusterThreshold k)
    {e : Ω → ι → ZMod 2} (he : ∀ ω i, e ω i ≠ 0 → ω ∈ fail i) :
    μ {ω | e ω + D (H *ᵥ e ω) ∉ W} ≤
      ENNReal.ofReal (Fintype.card ι / k * (√(p / clusterThreshold k) ^ d /
        (1 - √(p / clusterThreshold k)))) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hx : √(p / clusterThreshold k) = 2 * (Real.exp 1 * k) * √(p : ℝ) := by
    rw [sqrt_div_clusterThreshold]; ring
  have hx1 : √(p / clusterThreshold k) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (clusterThreshold_pos hk)]; exact hp
  rw [hx] at hx1 ⊢
  refine hloc.measure_le_of_count (P := NoCut (qubitGraph H))
    (N := fun m => (m * k + 1).choose (m - 1)) (by linarith)
    (one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) hk1)
    (fun m hm => mul_choose_le_exp_pow hk hm) (fun v m => card_noCut_le _ hdeg v) hx1
    fun ω hω => ?_
  obtain ⟨K, hcut, hne, hdK, hhalf⟩ := exists_cluster hd hD hω
  exact ⟨K, binSupp (e ω), hcut, hne, hdK, hhalf, fun i hi => he ω i (mem_binSupp.1 hi)⟩

/-- **Threshold for one check matrix, with the factor `1/d`.** Under the hypotheses of
`measure_decodingFailure_le` and for `d ≥ 1`, minimum-weight decoding leaves a residual
outside `W` with probability at most `(n/(dk)) (p/p₀)^(d/2) / (1 - (p/p₀)^(1/2))`. -/
theorem measure_decodingFailure_le_div {H : Matrix ρ ι (ZMod 2)}
    [DecidableRel (qubitGraph H).Adj]
    {W : Submodule (ZMod 2) (ι → ZMod 2)} {d k : ℕ} (hd1 : 1 ≤ d) (hk : 1 ≤ k)
    (hdeg : ∀ i, (qubitGraph H).degree i ≤ k + 1)
    (hd : ∀ c : ι → ZMod 2, H *ᵥ c = 0 → c ∉ W → d ≤ (binSupp c).card)
    {D : (ρ → ZMod 2) → ι → ZMod 2} (hD : IsMinWeightDecoder H D)
    {μ : Measure Ω} {fail : ι → Set Ω} {p : ℝ≥0} (hloc : LocalStoch μ fail p)
    (hp : (p : ℝ) < clusterThreshold k)
    {e : Ω → ι → ZMod 2} (he : ∀ ω i, e ω i ≠ 0 → ω ∈ fail i) :
    μ {ω | e ω + D (H *ᵥ e ω) ∉ W} ≤
      ENNReal.ofReal (Fintype.card ι / (d * k) * (√(p / clusterThreshold k) ^ d /
        (1 - √(p / clusterThreshold k)))) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hx : √(p / clusterThreshold k) = 2 * (Real.exp 1 * k) * √(p : ℝ) := by
    rw [sqrt_div_clusterThreshold]; ring
  have hx1 : √(p / clusterThreshold k) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (clusterThreshold_pos hk)]; exact hp
  rw [hx] at hx1 ⊢
  refine hloc.measure_le_of_count_div (P := NoCut (qubitGraph H))
    (N := fun m => (m * k + 1).choose (m - 1)) (by linarith)
    (one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) hk1)
    (fun m hm => mul_choose_le_exp_pow hk hm) (fun v m => card_noCut_le _ hdeg v) hx1 hd1
    fun ω hω => ?_
  obtain ⟨K, hcut, -, hdK, hhalf⟩ := exists_cluster hd hD hω
  exact ⟨K, binSupp (e ω), hcut, hdK, hhalf, fun i hi => he ω i (mem_binSupp.1 hi)⟩

/-- The bound in the form `(p / p₀)^(d/2)`. -/
theorem sqrt_div_pow_eq_rpow {k : ℕ} (hk : 1 ≤ k) (p : ℝ≥0) (d : ℕ) :
    √(p / clusterThreshold k) ^ d = ((p : ℝ) / clusterThreshold k) ^ ((d : ℝ) / 2) := by
  have : 0 ≤ (p : ℝ) / clusterThreshold k := div_nonneg p.coe_nonneg (clusterThreshold_pos hk).le
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul this]
  congr 1; ring

/-- A CSS code on the qubits `ι`: two binary check matrices with orthogonal
rows. The rows of `HX` are the `X`-type stabilizer generators and detect `Z`
errors; the rows of `HZ` are the `Z`-type generators and detect `X` errors. -/
structure CSSCode (ρ ρ' ι : Type*) [Fintype ι] where
  HX : Matrix ρ ι (ZMod 2)
  HZ : Matrix ρ' ι (ZMod 2)
  orthogonal : HX * HZᵀ = 0

namespace CSSCode

/-- The trivial operators of one type: combinations of the rows. -/
def rowSpace (H : Matrix ρ ι (ZMod 2)) : Submodule (ZMod 2) (ι → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range H)

/-- Every nontrivial logical operator of `X` type and of `Z` type has weight at
least `d`. -/
def DistanceAtLeast (Q : CSSCode ρ ρ' ι) (d : ℕ) : Prop :=
  (∀ c : ι → ZMod 2, Q.HZ *ᵥ c = 0 → c ∉ rowSpace Q.HX → d ≤ (binSupp c).card) ∧
    ∀ c : ι → ZMod 2, Q.HX *ᵥ c = 0 → c ∉ rowSpace Q.HZ → d ≤ (binSupp c).card

/-- The outcome is wrong: after correcting the `X` part `eX` and the `Z` part
`eZ` of the error, a nontrivial logical operator of one of the types is left. -/
def LogicalFailure (Q : CSSCode ρ ρ' ι) (DX : (ρ' → ZMod 2) → ι → ZMod 2)
    (DZ : (ρ → ZMod 2) → ι → ZMod 2) (eX eZ : ι → ZMod 2) : Prop :=
  eX + DX (Q.HZ *ᵥ eX) ∉ rowSpace Q.HX ∨ eZ + DZ (Q.HX *ᵥ eZ) ∉ rowSpace Q.HZ

/-- **Threshold for CSS codes of bounded degree.** Let every check have weight
at most `w`, let every qubit lie in at most `c` checks of each type, and let
`c(w-1) ≤ k + 1`. If the qubits fail with local stochastic noise at rate `p`
below `p₀ = 1/(2ek)²`, separate minimum-weight decoding of the two types fails
with probability at most `(2n/k) (p/p₀)^(d/2) / (1 - (p/p₀)^(1/2))`. -/
theorem measure_failure_le [Fintype ρ] [Fintype ρ'] (Q : CSSCode ρ ρ' ι) {d w c k : ℕ}
    (hd : Q.DistanceAtLeast d) (hk : 1 ≤ k) (hwc : c * (w - 1) ≤ k + 1)
    (hrowX : ∀ r, (univ.filter fun i => Q.HX r i ≠ 0).card ≤ w)
    (hcolX : ∀ i, (univ.filter fun r => Q.HX r i ≠ 0).card ≤ c)
    (hrowZ : ∀ r, (univ.filter fun i => Q.HZ r i ≠ 0).card ≤ w)
    (hcolZ : ∀ i, (univ.filter fun r => Q.HZ r i ≠ 0).card ≤ c)
    {DX : (ρ' → ZMod 2) → ι → ZMod 2} (hDX : IsMinWeightDecoder Q.HZ DX)
    {DZ : (ρ → ZMod 2) → ι → ZMod 2} (hDZ : IsMinWeightDecoder Q.HX DZ)
    {μ : Measure Ω} {fail : ι → Set Ω} {p : ℝ≥0} (hloc : LocalStoch μ fail p)
    (hp : (p : ℝ) < clusterThreshold k)
    {eX eZ : Ω → ι → ZMod 2} (heX : ∀ ω i, eX ω i ≠ 0 → ω ∈ fail i)
    (heZ : ∀ ω i, eZ ω i ≠ 0 → ω ∈ fail i) :
    μ {ω | Q.LogicalFailure DX DZ (eX ω) (eZ ω)} ≤
      ENNReal.ofReal (2 * Fintype.card ι / k *
        (((p : ℝ) / clusterThreshold k) ^ ((d : ℝ) / 2) /
          (1 - √(p / clusterThreshold k)))) := by
  classical
  have h1 := measure_decodingFailure_le hk
    (fun i => (degree_qubitGraph_le hrowZ hcolZ i).trans hwc) hd.1 hDX hloc hp heX
  have h2 := measure_decodingFailure_le hk
    (fun i => (degree_qubitGraph_le hrowX hcolX i).trans hwc) hd.2 hDZ hloc hp heZ
  have hx1 : √((p : ℝ) / clusterThreshold k) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (clusterThreshold_pos hk)]; exact hp
  refine (measure_union_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  have hnn : 0 ≤ (Fintype.card ι : ℝ) / k *
      (√((p : ℝ) / clusterThreshold k) ^ d /
        (1 - √((p : ℝ) / clusterThreshold k))) :=
    mul_nonneg (by positivity) (div_nonneg (by positivity) (by linarith))
  rw [← ENNReal.ofReal_add hnn hnn, ← sqrt_div_pow_eq_rpow hk]
  congr 1; ring

/-- **Threshold for CSS codes of bounded degree, with the factor `1/d`.** Under the
hypotheses of `CSSCode.measure_failure_le` and for `d ≥ 1`, separate minimum-weight
decoding of the two types fails with probability at most
`(2n/(dk)) (p/p₀)^(d/2) / (1 - (p/p₀)^(1/2))`. -/
theorem measure_failure_le_div [Fintype ρ] [Fintype ρ'] (Q : CSSCode ρ ρ' ι) {d w c k : ℕ}
    (hd1 : 1 ≤ d) (hd : Q.DistanceAtLeast d) (hk : 1 ≤ k) (hwc : c * (w - 1) ≤ k + 1)
    (hrowX : ∀ r, (univ.filter fun i => Q.HX r i ≠ 0).card ≤ w)
    (hcolX : ∀ i, (univ.filter fun r => Q.HX r i ≠ 0).card ≤ c)
    (hrowZ : ∀ r, (univ.filter fun i => Q.HZ r i ≠ 0).card ≤ w)
    (hcolZ : ∀ i, (univ.filter fun r => Q.HZ r i ≠ 0).card ≤ c)
    {DX : (ρ' → ZMod 2) → ι → ZMod 2} (hDX : IsMinWeightDecoder Q.HZ DX)
    {DZ : (ρ → ZMod 2) → ι → ZMod 2} (hDZ : IsMinWeightDecoder Q.HX DZ)
    {μ : Measure Ω} {fail : ι → Set Ω} {p : ℝ≥0} (hloc : LocalStoch μ fail p)
    (hp : (p : ℝ) < clusterThreshold k)
    {eX eZ : Ω → ι → ZMod 2} (heX : ∀ ω i, eX ω i ≠ 0 → ω ∈ fail i)
    (heZ : ∀ ω i, eZ ω i ≠ 0 → ω ∈ fail i) :
    μ {ω | Q.LogicalFailure DX DZ (eX ω) (eZ ω)} ≤
      ENNReal.ofReal (2 * Fintype.card ι / (d * k) *
        (((p : ℝ) / clusterThreshold k) ^ ((d : ℝ) / 2) /
          (1 - √(p / clusterThreshold k)))) := by
  classical
  have h1 := measure_decodingFailure_le_div hd1 hk
    (fun i => (degree_qubitGraph_le hrowZ hcolZ i).trans hwc) hd.1 hDX hloc hp heX
  have h2 := measure_decodingFailure_le_div hd1 hk
    (fun i => (degree_qubitGraph_le hrowX hcolX i).trans hwc) hd.2 hDZ hloc hp heZ
  have hx1 : √((p : ℝ) / clusterThreshold k) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (clusterThreshold_pos hk)]; exact hp
  refine (measure_union_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  have hnn : 0 ≤ (Fintype.card ι : ℝ) / (d * k) *
      (√((p : ℝ) / clusterThreshold k) ^ d /
        (1 - √((p : ℝ) / clusterThreshold k))) :=
    mul_nonneg (by positivity) (div_nonneg (by positivity) (by linarith))
  rw [← ENNReal.ofReal_add hnn hnn, ← sqrt_div_pow_eq_rpow hk]
  congr 1; ring

end CSSCode

end SKEFTHawking.FaultTolerance
