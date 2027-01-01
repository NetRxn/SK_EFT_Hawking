import SKEFTHawking.LossyPairHilbert
import SKEFTHawking.QuantumNetwork.TeleportationChannel

/-!
# The Hawking pair in a warm environment, in Fock space

Mode 1 of a two-mode squeezed vacuum with `t = tanh r` exchanges the fraction `δ` of its quanta with
an environment mode of mean occupation `m`. The channel is pure loss followed by a quantum-limited
amplifier of gain `1 + δ m`, given by Kraus operators in the Fock basis. This decomposition of
the thermal loss channel is standard and is taken as the definition. The file checks that it acts on
first and second moments with `X = √(1 - δ)` and `Y = δ (2 m + 1)`. That the channel is Gaussian is
not proved. The file computes the partial transpose of the output at every Fock cutoff, and
derives the logarithmic negativity and the separability threshold in Hilbert space.

* `tendsto_trace_lowering_pow`, `tendsto_trace_numberOp`, `tendsto_trace_quadratureSq`: the action
  of the channel on first and second moments, for every input matrix.
* `ptB_warmPairRaw`: the blocks of the partial transpose are the symmetric powers of `warmGen`.
* `tendsto_logNegB_warmPair`: the logarithmic negativity converges to `lossyLogNeg r δ m`.
* `logNegB_warmPair_pos_iff`: for `r ≠ 0` and every pair of cutoffs at least 2 it is positive
  exactly when `δ (1 + m) < 1`.
* `warmPairRaw_eq_sum_cohProj`, `isSeparableState_warmPair_iff`: at and above the threshold
  each truncated state is a finite mixture of products of coherent states, so it is separable.
* `twoLossLogNeg_pos_iff`, `exists_pos_le_logNegB_twoLossPair`: loss on both modes.

This is standard Gaussian quantum information (Simon 2000; Vidal and Werner 2002; Weedbrook et al.
2012) and no novelty is claimed. All states are finite matrices with Fock cutoffs, and the operator
on the infinite dimensional Fock space is not defined here. Separability is
proved for the squeezed vacuum as input only; that the channel is entanglement breaking for every
input when `δ (1 + m) ≥ 1` is not proved.

For loss on both modes into the vacuum the covariance matrix value is not identified with a limit of
Hilbert space values; only a positive lower bound, uniform in the cutoff, is proved. For warm
environments on both modes only covariance matrices are treated.
-/

namespace SKEFTHawking.LossyPairWarm

open Matrix Filter Topology
open SKEFTHawking.QuantumNetwork SKEFTHawking.LossyPairEntanglement SKEFTHawking.LossyPairFock
open SKEFTHawking.LossyPairHilbert
open scoped ComplexOrder Kronecker

noncomputable section

/-! ## The thermal loss channel -/

/-- Amplitude of the quantum-limited amplifier of gain `G` for the transition
`|j⟩ → |j + l⟩`. -/
def gainAmp (G : ℝ) (l j : ℕ) : ℝ :=
  √((j + l).choose l) * √(1 - G⁻¹) ^ l * √G⁻¹ ^ (j + 1)

/-- Kraus operator of the quantum-limited amplifier of gain `G` that adds `l` quanta, from the Fock
states `j < N` to the Fock states `a < K`:
`B_l |j⟩ = √(C(j+l,l)) √((G-1)/G)^l √G^(-(j+1)) |j + l⟩`. -/
def gainKraus (G : ℝ) (K N : ℕ) (l : Fin K) : Matrix (Fin K) (Fin N) ℂ :=
  Matrix.of fun a j => if (a : ℕ) = j + l then (gainAmp G l j : ℂ) else 0

/-- Gain `1 + δ m` of the amplifier in the decomposition of the thermal loss channel. -/
def warmGain (δ m : ℝ) : ℝ := 1 + δ * m

/-- Lost fraction `1 - (1 - δ) / (1 + δ m)` of the pure loss that precedes the amplifier. -/
def warmLoss (δ m : ℝ) : ℝ := 1 - (1 - δ) / warmGain δ m

/-- **Thermal loss channel** on the Fock states `n < N`, with output cut off at `a < K`: pure loss
of the fraction `warmLoss δ m`, then amplification with gain `warmGain δ m`. -/
def warmChannel (δ m : ℝ) (K : ℕ) {N : ℕ} (ρ : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin K) (Fin K) ℂ :=
  ∑ l, gainKraus (warmGain δ m) K N l * krausMap (lossKraus (warmLoss δ m) N) ρ *
    (gainKraus (warmGain δ m) K N l)ᴴ

/-- The annihilation operator on the Fock states `n < K`. -/
def lowering (K : ℕ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun i j => if (j : ℕ) = i + 1 then ((√(j : ℕ) : ℝ) : ℂ) else 0

/-- The number operator on the Fock states `n < K`. -/
def numberOp (K : ℕ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.diagonal fun i => ((i : ℕ) : ℂ)

private theorem one_le_warmGain {δ m : ℝ} (h0 : 0 ≤ δ) (hm : 0 ≤ m) : 1 ≤ warmGain δ m := by
  have := mul_nonneg h0 hm
  unfold warmGain; linarith

private theorem warmGain_mul {δ m : ℝ} (h0 : 0 ≤ δ) (hm : 0 ≤ m) :
    warmGain δ m * (1 - warmLoss δ m) = 1 - δ := by
  have := one_le_warmGain h0 hm
  have h : warmGain δ m ≠ 0 := by linarith
  unfold warmLoss
  field_simp
  ring

private theorem warmLoss_nonneg {δ m : ℝ} (h0 : 0 ≤ δ) (hm : 0 ≤ m) : 0 ≤ warmLoss δ m := by
  have h := one_le_warmGain h0 hm
  rw [warmLoss, sub_nonneg, div_le_one (by linarith)]
  linarith

private theorem warmLoss_le_one {δ m : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hm : 0 ≤ m) :
    warmLoss δ m ≤ 1 := by
  have h := one_le_warmGain h0 hm
  have : 0 ≤ (1 - δ) / warmGain δ m := div_nonneg (by linarith) (by linarith)
  unfold warmLoss; linarith

private def shiftOp (K p : ℕ) (h : ℕ → ℝ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun i j => if (j : ℕ) = i + p then (h j : ℂ) else 0

private theorem lowering_pow (K p : ℕ) :
    lowering K ^ p = shiftOp K p fun n => √(n.descFactorial p) := by
  induction p with
  | zero =>
    ext i j
    simp [shiftOp, Matrix.one_apply, Fin.ext_iff, eq_comm]
  | succ p ih =>
    ext i j
    rw [pow_succ', ih, Matrix.mul_apply]
    simp only [shiftOp, lowering, Matrix.of_apply]
    by_cases hij : (j : ℕ) = i + (p + 1)
    · rw [Finset.sum_eq_single (⟨i + 1, by omega⟩ : Fin K)]
      · rw [ite_eq_left rfl, ite_eq_left (by simp only; omega), ite_eq_left hij,
          ← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul,
          Nat.descFactorial_succ]
        simp only
        rw [show (j : ℕ) - p = i + 1 by omega]
      · intro k _ hk
        rw [ite_eq_right fun h => hk (Fin.ext h), zero_mul]
      · simp
    · rw [ite_eq_right hij]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h : (k : ℕ) = i + 1
      · rw [ite_eq_right (show ¬(j : ℕ) = k + p by omega), mul_zero]
      · rw [ite_eq_right h, zero_mul]

private theorem numberOp_eq (K : ℕ) : numberOp K = shiftOp K 0 fun n => n := by
  ext i j
  by_cases h : i = j
  · subst h; simp [numberOp, shiftOp]
  · rw [numberOp, Matrix.diagonal_apply_ne _ h, shiftOp, Matrix.of_apply,
      ite_eq_right fun h' => h (Fin.ext (by omega))]

private theorem trace_kraus {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ℕ}
    (T : Fin n → Matrix κ ι ℂ) (O : Matrix κ κ ℂ) (ρ : Matrix ι ι ℂ) :
    (O * ∑ l, T l * ρ * (T l)ᴴ).trace =
      ∑ i, ∑ j, (∑ l, ((T l)ᴴ * O * T l) i j) * ρ j i := by
  have h : ∀ l, (O * (T l * ρ * (T l)ᴴ)).trace = ((T l)ᴴ * O * T l * ρ).trace := fun l => by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_congr rfl fun l _ => h l, ← Matrix.trace_sum,
    ← Matrix.sum_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply (M := ∑ l, _), Matrix.sum_apply]

private theorem gain_entry (G : ℝ) (K N p : ℕ) (h : ℕ → ℝ) (l : Fin K) (i j : Fin N) :
    ((gainKraus G K N l)ᴴ * shiftOp K p h * gainKraus G K N l) i j =
      if (j : ℕ) = i + p then (if (j : ℕ) + l < K then
        ((gainAmp G l i * h (j + l) * gainAmp G l j : ℝ) : ℂ) else 0) else 0 := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, gainKraus, Matrix.of_apply, Matrix.mul_apply, shiftOp]
  split_ifs with hij hK
  · rw [Finset.sum_eq_single (⟨i + l, by omega⟩ : Fin K)]
    · rw [Finset.sum_eq_single (⟨j + l, hK⟩ : Fin K)]
      · rw [ite_eq_left rfl, ite_eq_left (by simp only; omega), ite_eq_left rfl, Complex.star_def,
          Complex.conj_ofReal]
        push_cast; ring
      · intro a _ ha
        rw [ite_eq_right (show ¬(a : ℕ) = j + l from fun h' => ha (Fin.ext h')), mul_zero]
      · simp
    · intro a _ ha
      rw [ite_eq_right fun h' => ha (Fin.ext h'), star_zero, zero_mul]
    · simp
  · refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.sum_eq_zero, mul_zero]
    intro b _
    have := b.2
    rw [ite_eq_right (show ¬(b : ℕ) = j + l by omega), mul_zero]
  · refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : (a : ℕ) = i + l
    · rw [Finset.sum_eq_zero, mul_zero]
      intro b _
      by_cases hb : (b : ℕ) = j + l
      · rw [ite_eq_right (show ¬(b : ℕ) = a + p by omega), zero_mul]
      · rw [ite_eq_right hb, mul_zero]
    · rw [ite_eq_right ha, star_zero, zero_mul]

private theorem tendsto_gain {G : ℝ} {N p : ℕ} {h : ℕ → ℝ} {c : ℕ → ℝ}
    (hs : ∀ i, HasSum (fun l => gainAmp G l i * h (i + p + l) * gainAmp G l (i + p)) (c i))
    (ρ : Matrix (Fin N) (Fin N) ℂ) :
    Tendsto (fun K => (shiftOp K p h * ∑ l, gainKraus G K N l * ρ * (gainKraus G K N l)ᴴ).trace)
      atTop (𝓝 (∑ i : Fin N, ∑ j : Fin N,
        (if (j : ℕ) = i + p then (c i : ℂ) else 0) * ρ j i)) := by
  simp only [trace_kraus, gain_entry]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => Tendsto.mul_const _ ?_
  split_ifs with hij
  · have hK : Tendsto (fun K : ℕ => K - (j : ℕ)) atTop atTop := tendsto_sub_atTop_nat _
    have h1 := (Complex.continuous_ofReal.tendsto _).comp ((hs i).tendsto_sum_nat.comp hK)
    refine h1.congr fun K => ?_
    simp only [Function.comp_apply]
    rw [Fin.sum_univ_eq_sum_range (fun l => if (j : ℕ) + l < K then
        ((gainAmp G l i * h (j + l) * gainAmp G l j : ℝ) : ℂ) else 0) K, Complex.ofReal_sum,
      ← Finset.sum_subset (Finset.range_mono (Nat.sub_le K j))]
    · refine Finset.sum_congr rfl fun l hl => ?_
      have := Finset.mem_range.mp hl
      rw [ite_eq_left (by omega), hij]
    · intro l _ hl
      rw [Finset.mem_range] at hl
      rw [ite_eq_right (by omega)]
  · simp

private theorem choose_mul_desc (i p l : ℕ) :
    (i + l).choose l * (i + p + l).descFactorial p =
      (i + p + l).choose l * (i + p).descFactorial p := by
  have h1 := Nat.descFactorial_eq_factorial_mul_choose (i + p + l) p
  have h2 := Nat.descFactorial_eq_factorial_mul_choose (i + p) p
  have h3 := Nat.choose_mul (n := i + p + l) (k := p + l) (s := l) (by omega)
  have h4 := Nat.choose_mul (n := i + p + l) (k := p + l) (s := p) (by omega)
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel] at h3
  rw [Nat.add_sub_cancel_left] at h4
  rw [show i + p + l - p = i + l by omega] at h4
  rw [Nat.choose_symm_add] at h4
  rw [h1, h2]
  calc _ = p.factorial * ((i + p + l).choose p * (i + l).choose l) := by ring
    _ = p.factorial * ((i + p + l).choose l * (i + p).choose p) := by rw [← h4, ← h3]
    _ = _ := by ring

private theorem gainAmp_mul {G : ℝ} (hG : 1 ≤ G) (i p l : ℕ) :
    gainAmp G l i * √((i + p + l).descFactorial p) * gainAmp G l (i + p) =
      √((i + p).descFactorial p) * √G⁻¹ ^ (2 * i + p + 2) *
        ((l + (i + p)).choose (i + p) * (1 - G⁻¹) ^ l) := by
  have hg : 0 ≤ 1 - G⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hG)
  have h1 : √((i + l).choose l) * √((i + p + l).descFactorial p) =
      √((i + p + l).choose l) * √((i + p).descFactorial p) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact_mod_cast congrArg (fun n : ℕ => √(n : ℝ)) (choose_mul_desc i p l)
  have h2 := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) ((i + p + l).choose l))
  have h3 : (l + (i + p)).choose (i + p) = (i + p + l).choose l := by
    rw [add_comm l, Nat.choose_symm_add]
  have h4 : (1 - G⁻¹) ^ l = √(1 - G⁻¹) ^ l * √(1 - G⁻¹) ^ l := by
    rw [← mul_pow, Real.mul_self_sqrt hg]
  rw [h3, h4, ← h2]
  unfold gainAmp
  calc _ = (√((i + l).choose l) * √((i + p + l).descFactorial p)) * √((i + p + l).choose l) *
        (√(1 - G⁻¹) ^ l * √(1 - G⁻¹) ^ l) * √G⁻¹ ^ (2 * i + p + 2) := by ring
    _ = _ := by rw [h1]; ring

private theorem hasSum_choose {G : ℝ} (hG : 1 ≤ G) (k : ℕ) :
    HasSum (fun l : ℕ => ((l + k).choose k : ℝ) * (1 - G⁻¹) ^ l) (G ^ (k + 1)) := by
  have hg : 0 ≤ 1 - G⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hG)
  have hi : 0 < G⁻¹ := inv_pos.mpr (by linarith)
  have h := hasSum_choose_mul_geometric_of_norm_lt_one k
    (r := 1 - G⁻¹) (by rw [Real.norm_of_nonneg hg]; linarith)
  simpa using h

private theorem hasSum_gain_lowering {G : ℝ} (hG : 1 ≤ G) (i p : ℕ) :
    HasSum (fun l => gainAmp G l i * √((i + p + l).descFactorial p) * gainAmp G l (i + p))
      (√G ^ p * √((i + p).descFactorial p)) := by
  have hG0 : 0 < √G := Real.sqrt_pos.mpr (by linarith)
  have h := (hasSum_choose hG (i + p)).mul_left
    (√((i + p).descFactorial p) * √G⁻¹ ^ (2 * i + p + 2))
  simp only [gainAmp_mul hG]
  convert h using 1
  have h2 : G = √G * √G := (Real.mul_self_sqrt (by linarith)).symm
  rw [Real.sqrt_inv]
  have h3 : G ^ (i + p + 1) = √G ^ (2 * i + p + 2) * √G ^ p := by
    conv_lhs => rw [h2]
    ring
  have h4 : (√G)⁻¹ ^ (2 * i + p + 2) * √G ^ (2 * i + p + 2) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hG0.ne', one_pow]
  rw [h3]
  linear_combination (-(√G ^ p * √((i + p).descFactorial p))) * h4

private theorem hasSum_gain_number {G : ℝ} (hG : 1 ≤ G) (i : ℕ) :
    HasSum (fun l => gainAmp G l i * ((i + 0 + l : ℕ) : ℝ) * gainAmp G l (i + 0))
      (G * i + (G - 1)) := by
  have hG0 : G ≠ 0 := by linarith
  have hi : 0 ≤ G⁻¹ := inv_nonneg.mpr (by linarith)
  have h := (((hasSum_choose hG (i + 1)).mul_left ((i : ℝ) + 1)).sub
    (hasSum_choose hG i)).mul_left (G⁻¹ ^ (i + 1))
  convert h using 1
  · funext l
    have h1 := gainAmp_mul hG i 0 l
    have h2 : √G⁻¹ ^ (2 * i + 0 + 2) = G⁻¹ ^ (i + 1) := by
      rw [show 2 * i + 0 + 2 = 2 * (i + 1) by ring, pow_mul, Real.sq_sqrt hi]
    rw [h2] at h1
    simp only [Nat.descFactorial_zero, Nat.cast_one, Real.sqrt_one, mul_one, one_mul,
      add_zero] at h1
    have h3 : ((i : ℝ) + 1) * (l + (i + 1)).choose (i + 1) =
        ((i : ℝ) + l + 1) * (l + i).choose i := by
      have := Nat.add_one_mul_choose_eq (l + i) i
      have h4 : ((l + i + 1 : ℕ) : ℝ) * (l + i).choose i =
          (l + i + 1).choose (i + 1) * ((i + 1 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h4
      rw [← add_assoc]
      linear_combination -h4
    simp only [add_zero]
    push_cast
    linear_combination ((i : ℝ) + l) * h1 - G⁻¹ ^ (i + 1) * (1 - G⁻¹) ^ l * h3
  · rw [pow_succ G (i + 1)]
    have : G⁻¹ ^ (i + 1) * G ^ (i + 1) = 1 := by rw [← mul_pow, inv_mul_cancel₀ hG0, one_pow]
    linear_combination (-(((i : ℝ) + 1) * G - 1)) * this

private theorem trace_shiftOp {N : ℕ} (p : ℕ) (h : ℕ → ℝ) (ρ : Matrix (Fin N) (Fin N) ℂ) :
    (shiftOp N p h * ρ).trace =
      ∑ i : Fin N, ∑ j : Fin N, (if (j : ℕ) = i + p then (h j : ℂ) else 0) * ρ j i := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, shiftOp, Matrix.of_apply]

private theorem loss_entry (δ : ℝ) (N p : ℕ) (h : ℕ → ℝ) (k i j : Fin N) :
    ((lossKraus δ N k)ᴴ * shiftOp N p h * lossKraus δ N k) i j =
      if (j : ℕ) = i + p then (if (k : ℕ) ≤ i then
        ((√((i : ℕ).choose k) * √(1 - δ) ^ ((i : ℕ) - k) * √δ ^ (k : ℕ) * h (j - k) *
          (√((j : ℕ).choose k) * √(1 - δ) ^ ((j : ℕ) - k) * √δ ^ (k : ℕ)) : ℝ) : ℂ)
        else 0) else 0 := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, lossKraus, Matrix.of_apply, Matrix.mul_apply, shiftOp]
  have hj := j.2
  have hi := i.2
  split_ifs with hij hK
  · rw [Finset.sum_eq_single (⟨i - k, by omega⟩ : Fin N)]
    · rw [Finset.sum_eq_single (⟨j - k, by omega⟩ : Fin N)]
      · rw [ite_eq_left (by simp only; omega), ite_eq_left (by simp only; omega),
          ite_eq_left (by simp only; omega), Complex.star_def, Complex.conj_ofReal]
        push_cast; ring
      · intro a _ ha
        rw [ite_eq_right (show ¬(j : ℕ) = a + k from
          fun h' => ha (Fin.ext (by simp only; omega))), mul_zero]
      · simp
    · intro a _ ha
      rw [ite_eq_right (show ¬(i : ℕ) = a + k from
        fun h' => ha (Fin.ext (by simp only; omega))), star_zero, zero_mul]
    · simp
  · refine Finset.sum_eq_zero fun a _ => ?_
    rw [ite_eq_right (show ¬(i : ℕ) = a + k by omega), star_zero, zero_mul]
  · refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : (i : ℕ) = a + k
    · rw [Finset.sum_eq_zero, mul_zero]
      intro b _
      by_cases hb : (j : ℕ) = b + k
      · rw [ite_eq_right (show ¬(b : ℕ) = a + p by omega), zero_mul]
      · rw [ite_eq_right hb, mul_zero]
    · rw [ite_eq_right ha, star_zero, zero_mul]

private theorem trace_loss {δ : ℝ} {N p : ℕ} {h d : ℕ → ℝ}
    (hs : ∀ i, ∑ k ∈ Finset.range (i + 1), (√(i.choose k) * √(1 - δ) ^ (i - k) * √δ ^ k *
      h (i + p - k) * (√((i + p).choose k) * √(1 - δ) ^ (i + p - k) * √δ ^ k)) = d i)
    (ρ : Matrix (Fin N) (Fin N) ℂ) :
    (shiftOp N p h * krausMap (lossKraus δ N) ρ).trace =
      ∑ i : Fin N, ∑ j : Fin N, (if (j : ℕ) = i + p then (d i : ℂ) else 0) * ρ j i := by
  rw [krausMap, trace_kraus]
  simp only [loss_entry]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  split_ifs with hij
  · rw [Fin.sum_univ_eq_sum_range (fun k => if k ≤ (i : ℕ) then
        ((√((i : ℕ).choose k) * √(1 - δ) ^ ((i : ℕ) - k) * √δ ^ k * h (j - k) *
          (√((j : ℕ).choose k) * √(1 - δ) ^ ((j : ℕ) - k) * √δ ^ k) : ℝ) : ℂ) else 0) N,
      ← hs i, Complex.ofReal_sum, ← Finset.sum_subset (Finset.range_mono (show i + 1 ≤ N from i.2))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have := Finset.mem_range.mp hk
      rw [ite_eq_left (by omega), hij]
    · intro k _ hk
      rw [Finset.mem_range] at hk
      rw [ite_eq_right (by omega)]
  · simp

private theorem sum_binomial (δ : ℝ) (i : ℕ) :
    ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * (δ ^ k * (1 - δ) ^ (i - k)) = 1 := by
  have h := add_pow δ (1 - δ) i
  rw [add_sub_cancel, one_pow] at h
  refine Eq.trans ?_ h.symm
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem sum_loss_lowering {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (p i : ℕ) :
    ∑ k ∈ Finset.range (i + 1), (√(i.choose k) * √(1 - δ) ^ (i - k) * √δ ^ k *
      √((i + p - k).descFactorial p) *
        (√((i + p).choose k) * √(1 - δ) ^ (i + p - k) * √δ ^ k)) =
      √(1 - δ) ^ p * √((i + p).descFactorial p) := by
  have hq : √(1 - δ) * √(1 - δ) = 1 - δ := Real.mul_self_sqrt (sub_nonneg.mpr h1)
  have hd : √δ * √δ = δ := Real.mul_self_sqrt h0
  refine Eq.trans ?_ ((congrArg (√(1 - δ) ^ p * √((i + p).descFactorial p) * ·)
    (sum_binomial δ i)).trans (mul_one _))
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hqn : (1 - δ) ^ n = √(1 - δ) ^ n * √(1 - δ) ^ n := by rw [← mul_pow, hq]
  have hdk : δ ^ k = √δ ^ k * √δ ^ k := by rw [← mul_pow, hd]
  rw [show n + k + p - k = n + p by omega, Nat.add_sub_cancel, show n + k + p = n + p + k by ring,
    hqn, hdk]
  have h2 : √((n + k).choose k) * √((n + p + k).descFactorial p) =
      √((n + p + k).choose k) * √((n + p).descFactorial p) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact_mod_cast congrArg (fun n : ℕ => √(n : ℝ)) (choose_mul_desc n p k)
  have h3 := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) ((n + k).choose k))
  linear_combination (-(√((n + k).choose k) * (√(1 - δ) ^ n * √(1 - δ) ^ n * √(1 - δ) ^ p *
    (√δ ^ k * √δ ^ k)))) * h2 + √((n + p + k).descFactorial p) * (√(1 - δ) ^ n *
      √(1 - δ) ^ n * √(1 - δ) ^ p * (√δ ^ k * √δ ^ k)) * h3

private theorem sum_loss_number {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (i : ℕ) :
    ∑ k ∈ Finset.range (i + 1), (√(i.choose k) * √(1 - δ) ^ (i - k) * √δ ^ k *
      ((i + 0 - k : ℕ) : ℝ) * (√((i + 0).choose k) * √(1 - δ) ^ (i + 0 - k) * √δ ^ k)) =
      (1 - δ) * i := by
  have hq : √(1 - δ) * √(1 - δ) = 1 - δ := Real.mul_self_sqrt (sub_nonneg.mpr h1)
  have hd : √δ * √δ = δ := Real.mul_self_sqrt h0
  have h : ∀ k, √(i.choose k) * √(1 - δ) ^ (i - k) * √δ ^ k *
      ((i + 0 - k : ℕ) : ℝ) * (√((i + 0).choose k) * √(1 - δ) ^ (i + 0 - k) * √δ ^ k) =
      (i.choose k * ((i - k : ℕ) : ℝ)) * (δ ^ k * (1 - δ) ^ (i - k)) := fun k => by
    have h3 := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) (i.choose k))
    calc _ = (√(i.choose k) * √(i.choose k)) * ((i - k : ℕ) : ℝ) *
          ((√δ * √δ) ^ k * (√(1 - δ) * √(1 - δ)) ^ (i - k)) := by
            simp only [add_zero]; ring
      _ = _ := by rw [h3, hq, hd]
  rw [Finset.sum_congr rfl fun k _ => h k]
  cases i with
  | zero => simp
  | succ i =>
    rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    refine Eq.trans ?_ ((congrArg ((1 - δ) * ((i + 1 : ℕ) : ℝ) * ·)
      (sum_binomial δ i)).trans (mul_one _))
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h4 : (i.choose k : ℝ) * ((i + 1 : ℕ) : ℝ) = (i + 1).choose k * ((i + 1 - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_mul_succ_eq i k
    rw [← h4, show i + 1 - k = i - k + 1 by omega]
    ring

/-- **The channel on powers of the annihilation operator.** For every input matrix `ρ` on finitely
many Fock states the thermal loss channel gives `tr (a^p Φ(ρ)) = √(1 - δ)^p tr (a^p ρ)` when the
output cutoff is removed. The case `p = 0` says that the channel preserves the trace. -/
theorem tendsto_trace_lowering_pow {δ m : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hm : 0 ≤ m) {N : ℕ}
    (ρ : Matrix (Fin N) (Fin N) ℂ) (p : ℕ) :
    Tendsto (fun K => (lowering K ^ p * warmChannel δ m K ρ).trace) atTop
      (𝓝 ((√(1 - δ) : ℂ) ^ p * (lowering N ^ p * ρ).trace)) := by
  have hG := one_le_warmGain h0 hm
  have h := tendsto_gain (h := fun n => √(n.descFactorial p))
    (c := fun i => √(warmGain δ m) ^ p * √((i + p).descFactorial p))
    (hasSum_gain_lowering hG · p) (krausMap (lossKraus (warmLoss δ m) N) ρ)
  simp only [lowering_pow, warmChannel]
  refine h.trans (le_of_eq (congrArg 𝓝 ?_))
  have hl := trace_loss (h := fun n => √(n.descFactorial p))
    (d := fun i => √(1 - warmLoss δ m) ^ p * √((i + p).descFactorial p))
    (sum_loss_lowering (warmLoss_nonneg h0 hm) (warmLoss_le_one h0 h1 hm) p) ρ
  have hr : √(warmGain δ m) * √(1 - warmLoss δ m) = √(1 - δ) := by
    rw [← Real.sqrt_mul (by linarith), warmGain_mul h0 hm]
  calc _ = (√(warmGain δ m) : ℂ) ^ p * (shiftOp N p (fun n => √(n.descFactorial p)) *
        krausMap (lossKraus (warmLoss δ m) N) ρ).trace := by
        rw [trace_shiftOp]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hij
        · rw [hij]; push_cast; ring
        · simp
    _ = _ := by
        rw [hl, trace_shiftOp, ← hr, Complex.ofReal_mul, mul_pow, mul_assoc]
        congr 1
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hij
        · rw [hij]; push_cast; ring
        · simp

/-- **The channel on the occupation number.** For every input matrix `ρ` the mean occupation goes
to `(1 - δ) n + δ m` when the output cutoff is removed: a fraction `δ` of the quanta is exchanged
with an environment of mean occupation `m`. -/
theorem tendsto_trace_numberOp {δ m : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hm : 0 ≤ m) {N : ℕ}
    (ρ : Matrix (Fin N) (Fin N) ℂ) :
    Tendsto (fun K => (numberOp K * warmChannel δ m K ρ).trace) atTop
      (𝓝 ((1 - δ : ℂ) * (numberOp N * ρ).trace + δ * m * ρ.trace)) := by
  have hG := one_le_warmGain h0 hm
  have h := tendsto_gain (h := fun n => (n : ℝ)) (p := 0)
    (c := fun i => warmGain δ m * i + (warmGain δ m - 1))
    (hasSum_gain_number hG) (krausMap (lossKraus (warmLoss δ m) N) ρ)
  simp only [numberOp_eq, warmChannel]
  refine h.trans (le_of_eq (congrArg 𝓝 ?_))
  have hl := trace_loss (h := fun n => (n : ℝ)) (p := 0) (d := fun i => (1 - warmLoss δ m) * i)
    (sum_loss_number (warmLoss_nonneg h0 hm) (warmLoss_le_one h0 h1 hm)) ρ
  have hl0 := trace_loss (h := fun n => √(n.descFactorial 0)) (p := 0)
    (d := fun i => √(1 - warmLoss δ m) ^ 0 * √((i + 0).descFactorial 0))
    (sum_loss_lowering (warmLoss_nonneg h0 hm) (warmLoss_le_one h0 h1 hm) 0) ρ
  have hr : (warmGain δ m : ℂ) * (1 - warmLoss δ m) = 1 - δ := by
    exact_mod_cast warmGain_mul h0 hm
  have hg : (δ * m : ℂ) = warmGain δ m - 1 := by rw [warmGain]; push_cast; ring
  have h1' : ρ.trace = (shiftOp N 0 (fun n => √(n.descFactorial 0)) * ρ).trace := by
    rw [← lowering_pow, pow_zero, Matrix.one_mul]
  calc _ = (warmGain δ m : ℂ) * (shiftOp N 0 (fun n => (n : ℝ)) *
        krausMap (lossKraus (warmLoss δ m) N) ρ).trace + (warmGain δ m - 1) *
          (shiftOp N 0 (fun n => √(n.descFactorial 0)) *
            krausMap (lossKraus (warmLoss δ m) N) ρ).trace := by
        rw [trace_shiftOp, trace_shiftOp]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hij
        · simp only [hij, add_zero, Nat.descFactorial_zero, Nat.cast_one, Real.sqrt_one]
          push_cast; ring
        · simp
    _ = _ := by
        rw [hl, hl0, h1', trace_shiftOp, trace_shiftOp, ← hr, hg]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hij
        · simp only [hij, add_zero, Nat.descFactorial_zero, Nat.cast_one, Real.sqrt_one, pow_zero]
          push_cast; ring
        · simp

/-- Normally ordered square `2 a†a + 1 + e^(-2iθ) a² + e^(2iθ) a†²` of the quadrature
`e^(-iθ) a + e^(iθ) a†` on the Fock states `n < K`; it is `1` in the vacuum. -/
def quadratureSq (K : ℕ) (θ : ℝ) : Matrix (Fin K) (Fin K) ℂ :=
  (2 : ℂ) • numberOp K + 1 + (Complex.exp (-(2 * θ * Complex.I)) • lowering K ^ 2 +
    star (Complex.exp (-(2 * θ * Complex.I))) • (lowering K ^ 2)ᴴ)

private theorem warmChannel_conjTranspose (δ m : ℝ) (K : ℕ) {N : ℕ}
    (ρ : Matrix (Fin N) (Fin N) ℂ) : (warmChannel δ m K ρ)ᴴ = warmChannel δ m K ρᴴ := by
  simp only [warmChannel, krausMap, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- **The channel on quadrature variances**: for every input matrix and every quadrature the second
moment goes to `(1 - δ) V + δ (2 m + 1)` when the output cutoff is removed. Together with
`tendsto_trace_lowering_pow` at `p = 1` this is the action on first and second moments of the
one-mode Gaussian channel with `X = √(1 - δ)` and `Y = δ (2 m + 1)` that
`LossyPairEntanglement.lossyCov` uses. Input matrices of the form `Tr₂ ((1 ⊗ B) ρ)` give the
correlations with a second mode. -/
theorem tendsto_trace_quadratureSq {δ m : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hm : 0 ≤ m) {N : ℕ}
    (ρ : Matrix (Fin N) (Fin N) ℂ) (θ : ℝ) :
    Tendsto (fun K => (quadratureSq K θ * warmChannel δ m K ρ).trace) atTop
      (𝓝 ((1 - δ : ℂ) * (quadratureSq N θ * ρ).trace + δ * (2 * m + 1) * ρ.trace)) := by
  have hadj : ∀ {K : ℕ} (A X : Matrix (Fin K) (Fin K) ℂ),
      (Aᴴ * X).trace = star (A * Xᴴ).trace := fun A X => by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.trace_mul_comm]
  have hn := tendsto_trace_numberOp h0 h1 hm ρ
  have ht := tendsto_trace_lowering_pow h0 h1 hm ρ 0
  have hl := tendsto_trace_lowering_pow h0 h1 hm ρ 2
  have hr := (Complex.continuous_conj.tendsto _).comp (tendsto_trace_lowering_pow h0 h1 hm ρᴴ 2)
  have hq : (√(1 - δ) : ℂ) ^ 2 = 1 - δ := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
  simp only [pow_zero, one_mul] at ht
  have h := ((hn.const_mul 2).add ht).add
    ((hl.const_mul (Complex.exp (-(2 * θ * Complex.I)))).add
      (hr.const_mul (star (Complex.exp (-(2 * θ * Complex.I))))))
  have he : ∀ {K : ℕ} (X : Matrix (Fin K) (Fin K) ℂ), (quadratureSq K θ * X).trace =
      2 * (numberOp K * X).trace + X.trace + (Complex.exp (-(2 * θ * Complex.I)) *
        (lowering K ^ 2 * X).trace + star (Complex.exp (-(2 * θ * Complex.I))) *
          star (lowering K ^ 2 * Xᴴ).trace) := fun X => by
    rw [← hadj]
    simp only [quadratureSq, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul]
  simp only [he, warmChannel_conjTranspose]
  refine h.trans (le_of_eq (congrArg 𝓝 ?_))
  simp only [hq, map_mul, map_sub, map_one, Complex.conj_ofReal, Complex.star_def]
  ring

/-! ## Symmetric powers on a rectangular Fock cutoff -/

/-- Matrix element `a, b` of the symmetric power `symPow s M`, with natural number indices. -/
def symElem (M : Matrix (Fin 2) (Fin 2) ℝ) (s a b : ℕ) : ℝ :=
  √(s.choose a) * symPowCoeff s M a b / √(s.choose b)

/-- The matrix that conserves the total occupation and whose block at total occupation `s` is
`symPow s M`, cut off to occupations below `K` and `N`. -/
def symBox (M : Matrix (Fin 2) (Fin 2) ℝ) (K N : ℕ) :
    Matrix (Fin K × Fin N) (Fin K × Fin N) ℂ :=
  Matrix.of fun p q => if (p.1 : ℕ) + p.2 = q.1 + q.2 then
    (symElem M (p.1 + p.2) p.1 q.1 : ℂ) else 0

private def symBlocks (M : Matrix (Fin 2) (Fin 2) ℝ) (L : ℕ) :
    Matrix (Σ s : Fin L, Fin ((s : ℕ) + 1)) (Σ s : Fin L, Fin ((s : ℕ) + 1)) ℂ :=
  Matrix.blockDiagonal' fun s : Fin L => (symPow s M).map Complex.ofReal

private theorem symBlocks_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (L : ℕ)
    (x y : Σ s : Fin L, Fin ((s : ℕ) + 1)) :
    symBlocks M L x y = if (x.1 : ℕ) = y.1 then (symElem M x.1 x.2 y.2 : ℂ) else 0 := by
  obtain ⟨s, a⟩ := x
  obtain ⟨s', b⟩ := y
  by_cases h : s = s'
  · subst h
    rw [symBlocks, Matrix.blockDiagonal'_apply_eq, ite_eq_left rfl]
    rfl
  · rw [symBlocks, Matrix.blockDiagonal'_apply_ne _ _ _ h, ite_eq_right fun h' => h (Fin.ext h')]

private theorem symBlocks_isHermitian {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm) (L : ℕ) :
    (symBlocks M L).IsHermitian := by
  rw [Matrix.IsHermitian, symBlocks, Matrix.blockDiagonal'_conjTranspose]
  congr 1
  funext s
  have h := symPow_transpose s M
  rw [hM.eq] at h
  conv_rhs => rw [h]
  ext i j
  simp [Matrix.conjTranspose_apply]

private theorem traceNorm_symBlocks (M : Matrix (Fin 2) (Fin 2) ℝ) (L : ℕ) :
    traceNorm (symBlocks M L) =
      ∑ s ∈ Finset.range L, traceNorm ((symPow s M).map Complex.ofReal) := by
  rw [symBlocks, traceNorm_blockDiagonal',
    Fin.sum_univ_eq_sum_range (fun s => traceNorm ((symPow s M).map Complex.ofReal))]

private def boxToBlocks (K N : ℕ) (p : Fin K × Fin N) : Σ s : Fin (K + N), Fin ((s : ℕ) + 1) :=
  ⟨⟨(p.1 : ℕ) + p.2, by have := p.1.2; have := p.2.2; omega⟩, ⟨p.1, by simp only; omega⟩⟩

private theorem boxToBlocks_injective (K N : ℕ) : Function.Injective (boxToBlocks K N) := by
  intro p q h
  have h1 := congrArg (fun x : Σ s : Fin (K + N), Fin ((s : ℕ) + 1) => (x.1 : ℕ)) h
  have h2 := congrArg (fun x : Σ s : Fin (K + N), Fin ((s : ℕ) + 1) => (x.2 : ℕ)) h
  simp only [boxToBlocks] at h1 h2
  exact Prod.ext (Fin.ext h2) (Fin.ext (by omega))

private theorem symBox_eq (M : Matrix (Fin 2) (Fin 2) ℝ) (K N : ℕ) :
    symBox M K N = (symBlocks M (K + N)).submatrix (boxToBlocks K N) (boxToBlocks K N) := by
  ext p q
  rw [Matrix.submatrix_apply, symBlocks_apply]
  rfl

private def blocksToBox (K N : ℕ) (x : Σ s : Fin (min K N), Fin ((s : ℕ) + 1)) : Fin K × Fin N :=
  (⟨x.2, by have := x.1.2; have := x.2.2; omega⟩, ⟨x.1 - x.2, by have := x.1.2; omega⟩)

private theorem symBlocks_eq (M : Matrix (Fin 2) (Fin 2) ℝ) (K N : ℕ) :
    symBlocks M (min K N) = (symBox M K N).submatrix (blocksToBox K N) (blocksToBox K N) := by
  ext x y
  have hx : (x.2 : ℕ) + (x.1 - x.2) = x.1 := by have := x.2.2; omega
  have hy : (y.2 : ℕ) + (y.1 - y.2) = y.1 := by have := y.2.2; omega
  rw [Matrix.submatrix_apply, symBlocks_apply, symBox, Matrix.of_apply]
  simp only [blocksToBox, hx, hy]

private theorem blocksToBox_injective (K N : ℕ) : Function.Injective (blocksToBox K N) := by
  rintro ⟨s, a⟩ ⟨s', b⟩ h
  have h1 := congrArg (fun p : Fin K × Fin N => (p.1 : ℕ)) h
  have h2 := congrArg (fun p : Fin K × Fin N => (p.2 : ℕ)) h
  simp only [blocksToBox] at h1 h2
  have ha := a.2
  have hb := b.2
  have hs : s = s' := Fin.ext (by omega)
  subst hs
  rw [Fin.ext h1]

private theorem symBox_isHermitian {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm) (K N : ℕ) :
    (symBox M K N).IsHermitian := by
  rw [symBox_eq]; exact (symBlocks_isHermitian hM _).submatrix _

private theorem symPow_spectral (s : ℕ) {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm) :
    ∃ (V : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) (e : Fin 2 → ℝ), Vᵀ * V = 1 ∧
      symPow s M = V * Matrix.diagonal (fun a : Fin (s + 1) =>
        e 0 ^ (a : ℕ) * e 1 ^ (s - (a : ℕ))) * Vᵀ ∧ e 0 + e 1 = M.trace ∧ e 0 * e 1 = M.det := by
  have hH : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hM
  have hU := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hU
  have hMU := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at hMU
  have hMU' : M = (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ) *
    Matrix.diagonal hH.eigenvalues * (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := hMU
  refine ⟨symPow s (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ), hH.eigenvalues, ?_, ?_,
    ?_, ?_⟩
  · rw [← symPow_transpose, ← symPow_mul, hU, ← Matrix.diagonal_one, symPow_diagonal]
    simp
  · conv_lhs => rw [hMU']
    rw [symPow_mul, symPow_mul, symPow_diagonal, symPow_transpose]
  · have h := hH.trace_eq_sum_eigenvalues
    rw [Fin.sum_univ_two] at h; exact h.symm
  · have h := hH.det_eq_prod_eigenvalues
    rw [Fin.prod_univ_two] at h; exact h.symm

private theorem roots_eq {a b μ ν : ℝ} (ht : a + b = μ + ν) (hd : a * b = μ * ν) :
    (a = μ ∧ b = ν) ∨ (a = ν ∧ b = μ) := by
  have : (a - μ) * (a - ν) = 0 := by linear_combination a * ht - hd
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩

private theorem sum_pow_swap (x y : ℝ) (s : ℕ) :
    ∑ j ∈ Finset.range (s + 1), x ^ j * y ^ (s - j) =
      ∑ j ∈ Finset.range (s + 1), y ^ j * x ^ (s - j) := by
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show s + 1 - 1 - j = s - j by omega, show s - (s - j) = j by omega, mul_comm]

/-- **Trace of a symmetric power** of a symmetric matrix with eigenvalues `μ`, `ν`. -/
theorem trace_symPow (s : ℕ) {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm) {μ ν : ℝ}
    (ht : μ + ν = M.trace) (hd : μ * ν = M.det) :
    (symPow s M).trace = ∑ j ∈ Finset.range (s + 1), μ ^ j * ν ^ (s - j) := by
  obtain ⟨V, e, hV, hS, hte, hde⟩ := symPow_spectral s hM
  rw [hS, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul, Matrix.trace_diagonal,
    Fin.sum_univ_eq_sum_range (fun a => e 0 ^ a * e 1 ^ (s - a))]
  rcases roots_eq (hte.trans ht.symm) (hde.trans hd.symm) with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [h, h']
  · rw [h, h', sum_pow_swap]

/-- Symmetric powers of a positive semidefinite matrix are positive semidefinite. -/
theorem posSemidef_symPow (s : ℕ) {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm)
    (ht : 0 ≤ M.trace) (hd : 0 ≤ M.det) : ((symPow s M).map Complex.ofReal).PosSemidef := by
  obtain ⟨V, e, -, hS, hte, hde⟩ := symPow_spectral s hM
  rw [← hte] at ht
  rw [← hde] at hd
  have he : 0 ≤ e 0 ∧ 0 ≤ e 1 := by
    constructor <;> by_contra h <;> nlinarith
  have hD : (Matrix.diagonal fun a : Fin (s + 1) =>
      ((e 0 ^ (a : ℕ) * e 1 ^ (s - (a : ℕ)) : ℝ) : ℂ)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun a => Complex.zero_le_real.mpr
      (mul_nonneg (pow_nonneg he.1 _) (pow_nonneg he.2 _))
  have h := hD.mul_mul_conjTranspose_same (V.map Complex.ofReal)
  convert h using 1
  have h' := congrArg (fun A : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ => A.map Complex.ofRealHom) hS
  simp only [Matrix.map_mul] at h'
  refine h'.trans ?_
  congr 1
  congr 1
  rw [Matrix.diagonal_map (map_zero _)]
  rfl

private theorem posSemidef_symBox {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm)
    (ht : 0 ≤ M.trace) (hd : 0 ≤ M.det) (K N : ℕ) : (symBox M K N).PosSemidef := by
  rw [symBox_eq]
  refine Matrix.PosSemidef.submatrix ?_ _
  have hB : ∀ s : Fin (K + N), (symPow (s : ℕ) M).map Complex.ofReal =
      psdSqrt (posSemidef_symPow (s : ℕ) hM ht hd) *
        (psdSqrt (posSemidef_symPow (s : ℕ) hM ht hd))ᴴ := fun s => by
    rw [(psdSqrt_isHermitian _).eq, psdSqrt_mul_self]
  rw [symBlocks, funext hB, Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_conjTranspose]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- Trace of `symBox`, as a real number. -/
private def symBoxTrace (M : Matrix (Fin 2) (Fin 2) ℝ) (K N : ℕ) : ℝ :=
  ∑ p : Fin K × Fin N, symElem M (p.1 + p.2) p.1 p.1

private theorem trace_symBox (M : Matrix (Fin 2) (Fin 2) ℝ) (K N : ℕ) :
    (symBox M K N).trace = (symBoxTrace M K N : ℂ) := by
  simp [Matrix.trace, symBox, symBoxTrace]

private theorem sum_comp_injective_le {ι κ : Type*} [Fintype ι] [Fintype κ] {f : κ → ι}
    (hf : Function.Injective f) {D : ι → ℝ} (hD : ∀ i, 0 ≤ D i) : ∑ k, D (f k) ≤ ∑ i, D i := by
  calc ∑ k, D (f k) = ∑ i ∈ Finset.univ.map ⟨f, hf⟩, D i := by rw [Finset.sum_map]; rfl
    _ ≤ ∑ i, D i := Finset.sum_le_univ_sum_of_nonneg hD

private theorem sum_blocks_diag (M : Matrix (Fin 2) (Fin 2) ℝ) (L : ℕ) :
    ∑ x : Σ s : Fin L, Fin ((s : ℕ) + 1), symElem M x.1 x.2 x.2 =
      ∑ s ∈ Finset.range L, (symPow s M).trace := by
  rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range (fun s => (symPow s M).trace)]
  rfl

private theorem hasSum_blocks {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) :
    HasSum (fun s : ℕ => ∑ j ∈ Finset.range (s + 1), x ^ j * y ^ (s - j))
      ((1 - x) * (1 - y))⁻¹ := by
  have hfx := (summable_geometric_of_norm_lt_one (x := x) hx).norm
  have hfy := (summable_geometric_of_norm_lt_one (x := y) hy).norm
  have hs := (summable_norm_sum_mul_range_of_summable_norm hfx hfy).of_norm
  have ht := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hfx hfy
  rw [tsum_geometric_of_norm_lt_one hx, tsum_geometric_of_norm_lt_one hy, ← mul_inv] at ht
  rw [ht]
  exact hs.hasSum

private theorem tendsto_min_nat : Tendsto (fun p : ℕ × ℕ => min p.1 p.2) atTop atTop :=
  tendsto_atTop.mpr fun b => by
    filter_upwards [eventually_ge_atTop (b, b)] with p hp using le_min hp.1 hp.2

private theorem tendsto_add_nat : Tendsto (fun p : ℕ × ℕ => p.1 + p.2) atTop atTop :=
  tendsto_atTop_mono (fun p => (min_le_left p.1 p.2).trans (Nat.le_add_right _ _)) tendsto_min_nat

private theorem tendsto_traceNorm_symBox {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm) {μ ν : ℝ}
    (ht : μ + ν = M.trace) (hd : μ * ν = M.det) (hμ : |μ| < 1) (hν : |ν| < 1) :
    Tendsto (fun p : ℕ × ℕ => traceNorm (symBox M p.1 p.2)) atTop
      (𝓝 ((1 - |μ|) * (1 - |ν|))⁻¹) := by
  have h : HasSum (fun s => traceNorm ((symPow s M).map Complex.ofReal))
      ((1 - |μ|) * (1 - |ν|))⁻¹ := by
    simp only [traceNorm_symPow _ hM ht hd]
    exact hasSum_blocks (by rwa [abs_abs]) (by rwa [abs_abs])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (h.tendsto_sum_nat.comp tendsto_min_nat) (h.tendsto_sum_nat.comp tendsto_add_nat)
    (fun p => ?_) (fun p => ?_)
  · simp only [Function.comp_apply]
    rw [← traceNorm_symBlocks, symBlocks_eq]
    exact traceNorm_submatrix_le (blocksToBox_injective _ _) (symBox_isHermitian hM _ _)
  · simp only [Function.comp_apply]
    rw [← traceNorm_symBlocks, symBox_eq]
    exact traceNorm_submatrix_le (boxToBlocks_injective _ _) (symBlocks_isHermitian hM _)

private theorem tendsto_symBoxTrace {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm) {μ ν : ℝ}
    (ht : μ + ν = M.trace) (hd : μ * ν = M.det) (hμ : |μ| < 1) (hν : |ν| < 1)
    (hdiag : ∀ s a, 0 ≤ symElem M s a a) :
    Tendsto (fun p : ℕ × ℕ => symBoxTrace M p.1 p.2) atTop (𝓝 ((1 - μ) * (1 - ν))⁻¹) := by
  have h : HasSum (fun s => (symPow s M).trace) ((1 - μ) * (1 - ν))⁻¹ := by
    simp only [trace_symPow _ hM ht hd]
    exact hasSum_blocks hμ hν
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (h.tendsto_sum_nat.comp tendsto_min_nat) (h.tendsto_sum_nat.comp tendsto_add_nat)
    (fun p => ?_) (fun p => ?_)
  · simp only [Function.comp_apply]
    rw [← sum_blocks_diag]
    refine le_trans (le_of_eq ?_) (sum_comp_injective_le (blocksToBox_injective p.1 p.2)
      (D := fun q => symElem M (q.1 + q.2) q.1 q.1) fun q => hdiag _ _)
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx : (x.2 : ℕ) + (x.1 - x.2) = x.1 := by have := x.2.2; omega
    simp only [blocksToBox, hx]
  · simp only [Function.comp_apply]
    rw [← sum_blocks_diag]
    exact sum_comp_injective_le (boxToBlocks_injective p.1 p.2)
      (D := fun x : Σ s : Fin (p.1 + p.2), Fin ((s : ℕ) + 1) => symElem M x.1 x.2 x.2)
      fun q => hdiag _ _

/-! ## The partial transpose of the warm pair -/

/-- Kraus operators of the thermal loss channel acting on mode 1 of the truncated squeezed vacuum:
the pure loss gives `LossyPairHilbert.lossyPair`, and the amplifier acts on the result. Mode 1 is
cut off at `K` after the amplifier, so the trace is at most one (a remark) and tends to one
(`tendsto_trace_warmPairRaw`). -/
def warmPairRaw (r δ m : ℝ) (K N : ℕ) : Matrix (Fin K × Fin N) (Fin K × Fin N) ℂ :=
  ∑ l, (gainKraus (warmGain δ m) K N l ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) *
    lossyPair r (warmLoss δ m) N *
      (gainKraus (warmGain δ m) K N l ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ))ᴴ

/-- The `2 × 2` matrix whose symmetric powers are the blocks of the partial transpose of the pair
in a warm environment, `t = tanh r`. -/
def warmGen (t δ m : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![δ * m / (1 + δ * m), t * √(1 - δ) / (1 + δ * m);
     t * √(1 - δ) / (1 + δ * m), t ^ 2 * (δ * (1 + m)) / (1 + δ * m)]

private def stepGen (t η G : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - G⁻¹, t * (√G⁻¹ * √(1 - η)); t * (√G⁻¹ * √(1 - η)), t ^ 2 * η]

private theorem warmGen_eq (t : ℝ) {δ m : ℝ} (h0 : 0 ≤ δ) (hm : 0 ≤ m) :
    warmGen t δ m = stepGen t (warmLoss δ m) (warmGain δ m) := by
  have hG := one_le_warmGain h0 hm
  have hG0 : warmGain δ m ≠ 0 := by linarith
  have h1 : √(warmGain δ m)⁻¹ * √(1 - warmLoss δ m) = √(1 - δ) / warmGain δ m := by
    have h2 : (warmGain δ m)⁻¹ * (1 - warmLoss δ m) = (1 - δ) / warmGain δ m ^ 2 := by
      unfold warmLoss; field_simp; ring
    rw [← Real.sqrt_mul (inv_nonneg.mpr (by linarith)), h2, Real.sqrt_div' _ (sq_nonneg _),
      Real.sqrt_sq (by linarith)]
  have h3 : 1 - (warmGain δ m)⁻¹ = δ * m / warmGain δ m := by
    field_simp; unfold warmGain; ring
  have h4 : warmLoss δ m = δ * (1 + m) / warmGain δ m := by
    unfold warmLoss; field_simp; unfold warmGain; ring
  rw [stepGen, h1, h3]
  nth_rw 1 [h4]
  unfold warmGen warmGain
  simp only [mul_div_assoc]

private theorem coeff_linear_pow (a b : ℝ) (n k : ℕ) :
    ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^ n).coeff k =
      n.choose k * a ^ k * b ^ (n - k) := by
  have h : ∀ m, (Polynomial.C a * Polynomial.X) ^ m * Polynomial.C b ^ (n - m) *
      ((n.choose m : ℕ) : Polynomial ℝ) =
      Polynomial.C (n.choose m * a ^ m * b ^ (n - m)) * Polynomial.X ^ m := fun m => by
    simp only [map_mul, map_pow, map_natCast, mul_pow]; ring
  rw [add_pow, Finset.sum_congr rfl fun m _ => h m, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hk
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by simpa using hk)]; simp

private theorem symElem_eq_sum (g x y : ℝ) (s a b : ℕ) :
    symElem !![g, x; x, y] s a b = ∑ l ∈ Finset.range (b + 1), √(s.choose a) *
      ((a.choose l * g ^ l * x ^ (a - l)) *
        ((s - a).choose (b - l) * x ^ (b - l) * y ^ (s - a - (b - l)))) / √(s.choose b) := by
  rw [symElem, symPowCoeff, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [coeff_linear_pow]

private theorem symElem_diag_nonneg {g y : ℝ} (hg : 0 ≤ g) (x : ℝ) (hy : 0 ≤ y) (s a : ℕ) :
    0 ≤ symElem !![g, x; x, y] s a a := by
  rw [symElem_eq_sum]
  refine Finset.sum_nonneg fun l _ => ?_
  have h : (a.choose l * g ^ l * x ^ (a - l)) *
        ((s - a).choose (a - l) * x ^ (a - l) * y ^ (s - a - (a - l))) =
      a.choose l * g ^ l * (s - a).choose (a - l) * y ^ (s - a - (a - l)) * (x ^ (a - l)) ^ 2 := by
    ring
  rw [h]
  positivity

private theorem choose_multinomial (i j l k : ℕ) :
    (i + l + (j + k)).choose (i + l) * (i + l).choose l * (j + k).choose j =
      (i + l + (j + k)).choose (j + l) * (j + l).choose l * (i + k).choose i := by
  have h : ∀ a b : ℕ, (a + b).choose a * (a.factorial * b.factorial) = (a + b).factorial :=
    fun a b => by
      have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
      rw [Nat.add_sub_cancel_left] at this
      rw [← this]; ring
  have h' : ∀ a b : ℕ, (a + b).choose b * (a.factorial * b.factorial) = (a + b).factorial :=
    fun a b => by rw [← h a b, Nat.choose_symm_add]
  have hs : i + l + (j + k) = j + l + (i + k) := by ring
  have h1 := h (i + l) (j + k)
  have h2 := h (j + l) (i + k)
  rw [← hs] at h2
  rw [← h' i l, ← h j k] at h1
  rw [← h' j l, ← h i k] at h2
  have hp : 0 < i.factorial * l.factorial * (j.factorial * k.factorial) := by positivity
  refine Nat.eq_of_mul_eq_mul_right hp ?_
  calc _ = _ := by ring
    _ = _ := h1.trans h2.symm
    _ = _ := by ring

private theorem gain_term {G : ℝ} (hG : 1 ≤ G) (t η : ℝ) (i j l k : ℕ) :
    gainAmp G l i * gainAmp G l j * lossyElem t η (i + (j + k)) i j =
      G⁻¹ * (√((i + l + (j + k)).choose (i + l)) *
        (((i + l).choose l * (1 - G⁻¹) ^ l * (t * (√G⁻¹ * √(1 - η))) ^ i) *
          ((j + k).choose j * (t * (√G⁻¹ * √(1 - η))) ^ j * (t ^ 2 * η) ^ k)) /
        √((i + l + (j + k)).choose (j + l))) := by
  have hg : 0 ≤ 1 - G⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hG)
  have hi : 0 ≤ G⁻¹ := inv_nonneg.mpr (by linarith)
  have hm : ((i + l + (j + k)).choose (i + l) : ℝ) * (i + l).choose l * (j + k).choose j =
      (i + l + (j + k)).choose (j + l) * (j + l).choose l * (i + k).choose i := by
    exact_mod_cast choose_multinomial i j l k
  have hpos : 0 < √((i + l + (j + k)).choose (j + l) : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos (by omega))
  have hsq : √((i + l).choose l : ℝ) * √((j + l).choose l : ℝ) *
      √(((j + k).choose j : ℝ) * (i + k).choose i) * √((i + l + (j + k)).choose (j + l) : ℝ) =
      √((i + l + (j + k)).choose (i + l) : ℝ) * ((i + l).choose l * (j + k).choose j) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_mul (by positivity)]
    refine (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr ?_
    have h1 := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) ((i + l + (j + k)).choose (i + l)))
    linear_combination (-(((i + l).choose l : ℝ) * (j + k).choose j) ^ 2) * h1 -
      (((i + l).choose l : ℝ) * (j + k).choose j) * hm
  have hl : lossyElem t η (i + (j + k)) i j = t ^ (j + k) * t ^ (i + k) *
      √((j + k).choose j * (i + k).choose i) * √(1 - η) ^ (i + j) * η ^ k := by
    rw [lossyElem, ite_eq_left (by omega), show i + (j + k) - i = j + k by omega,
      show i + (j + k) - j = i + k by omega, show i + (j + k) - (i + j) = k by omega]
  have hgl : (1 - G⁻¹) ^ l = √(1 - G⁻¹) ^ l * √(1 - G⁻¹) ^ l := by
    rw [← mul_pow, Real.mul_self_sqrt hg]
  have hGG : G⁻¹ = √G⁻¹ * √G⁻¹ := (Real.mul_self_sqrt hi).symm
  rw [hl, hgl, ← mul_div_assoc, eq_div_iff hpos.ne']
  unfold gainAmp
  generalize √(1 - G⁻¹) = u at *
  calc _ = (√((i + l).choose l : ℝ) * √((j + l).choose l : ℝ) *
      √(((j + k).choose j : ℝ) * (i + k).choose i) * √((i + l + (j + k)).choose (j + l) : ℝ)) *
        ((√G⁻¹ * √G⁻¹) * (u ^ l * u ^ l * √G⁻¹ ^ (i + j) * (t ^ (j + k) * t ^ (i + k)) *
          √(1 - η) ^ (i + j) * η ^ k)) := by ring
    _ = _ := by rw [hsq, ← hGG]; ring

private theorem kron_conj_apply {K N : ℕ} (B : Matrix (Fin K) (Fin N) ℂ)
    (X : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) (a a' : Fin K) (c c' : Fin N) :
    ((B ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) * X *
      (B ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ))ᴴ) (a, c) (a', c') =
      ∑ j, ∑ j', B a j * X (j, c) (j', c') * star (B a' j') := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, apply_ite star, star_zero, Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem mul_conj_apply {K N : ℕ} (B : Matrix (Fin K) (Fin N) ℂ)
    (Y : Matrix (Fin N) (Fin N) ℂ) (a a' : Fin K) :
    (B * Y * Bᴴ) a a' = ∑ j, ∑ j', B a j * Y j j' * star (B a' j') := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- **The pair is the squeezed vacuum after `warmChannel` on mode 1**: for fixed states `c`, `c'` of
mode 2 the output is the one-mode channel applied to the corresponding block of the input. -/
theorem warmPairRaw_apply_eq_warmChannel (r δ m : ℝ) {K N : ℕ} (a a' : Fin K) (c c' : Fin N) :
    warmPairRaw r δ m K N (a, c) (a', c') =
      warmChannel δ m K (Matrix.of fun j j' => truncatedPair r N (j, c) (j', c')) a a' := by
  have h : ∀ j j', lossyPair r (warmLoss δ m) N (j, c) (j', c') =
      krausMap (lossKraus (warmLoss δ m) N)
        (Matrix.of fun j j' => truncatedPair r N (j, c) (j', c')) j j' := fun j j' => by
    simp only [lossyPair, krausMap, Matrix.sum_apply, kron_conj_apply, mul_conj_apply,
      Matrix.of_apply]
  simp only [warmPairRaw, warmChannel, Matrix.sum_apply, kron_conj_apply, mul_conj_apply, h]

private theorem gain_conj_apply (r η G : ℝ) (hη : 0 ≤ η) {K N : ℕ} (l : Fin K) (a a' : Fin K)
    (b b' : Fin N) :
    ((gainKraus G K N l ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) * lossyPair r η N *
      (gainKraus G K N l ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ))ᴴ) (a, b') (a', b) =
      (((∑ n ∈ Finset.range N, (Real.tanh r ^ 2) ^ n)⁻¹ *
        if (a : ℕ) + b = a' + b' ∧ (l : ℕ) ≤ a ∧ (l : ℕ) ≤ a' ∧ (a' : ℕ) ≤ l + b then
          gainAmp G l (a - l) * gainAmp G l (a' - l) *
            lossyElem (Real.tanh r) η (a - l + b) (a - l) (a' - l) else 0 : ℝ) : ℂ) := by
  have hX : ∀ j j' : Fin N, lossyPair r η N (j, b') (j', b) =
      ptB (lossyPair r η N) (j, b) (j', b') := fun _ _ => rfl
  simp only [kron_conj_apply, hX, ptB_lossyPair_apply r hη]
  have hb := b.2
  have hb' := b'.2
  split_ifs with h
  · obtain ⟨hs, h1, h2, h3⟩ := h
    rw [Finset.sum_eq_single (⟨a - l, by omega⟩ : Fin N)]
    · rw [Finset.sum_eq_single (⟨a' - l, by omega⟩ : Fin N)]
      · simp only [gainKraus, Matrix.of_apply]
        rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
          Complex.star_def, Complex.conj_ofReal]
        push_cast; ring
      · intro j _ hj
        rw [gainKraus, Matrix.of_apply, Matrix.of_apply, ite_eq_right (show ¬(a' : ℕ) = j + l from
          fun h' => hj (Fin.ext (by simp only; omega))), star_zero, mul_zero]
      · simp
    · intro j _ hj
      refine Finset.sum_eq_zero fun j' _ => ?_
      rw [gainKraus, Matrix.of_apply, Matrix.of_apply, ite_eq_right (show ¬(a : ℕ) = j + l from
        fun h' => hj (Fin.ext (by simp only; omega))), zero_mul, zero_mul]
    · simp
  · rw [mul_zero, Complex.ofReal_zero]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ => ?_
    simp only [gainKraus, Matrix.of_apply]
    by_cases h1 : (a : ℕ) = j + l
    · by_cases h2 : (a' : ℕ) = j' + l
      · by_cases h3 : (j : ℕ) + b = j' + b'
        · rw [ite_eq_left h3, lossyElem,
            ite_eq_right (show ¬(j : ℕ) + j' ≤ j + b by omega)]
          simp
        · rw [ite_eq_right h3]; simp
      · rw [ite_eq_right h2]; simp
    · rw [ite_eq_right h1]; simp

/-- **The partial transpose in a warm environment.** It conserves the total occupation, and its
block at total occupation `s` is the `s`-th symmetric power of `warmGen (tanh r) δ m`, up to the
factor `1 / (1 + δ m)` of the amplifier and the normalisation of the truncated squeezed vacuum. The
statement is exact for every pair of cutoffs and is derived from the Kraus operators. -/
theorem ptB_warmPairRaw (r : ℝ) {δ m : ℝ} (h0 : 0 ≤ δ) (hm : 0 ≤ m) (K N : ℕ) :
    ptB (warmPairRaw r δ m K N) =
      (((∑ n ∈ Finset.range N, (Real.tanh r ^ 2) ^ n)⁻¹ * (1 + δ * m)⁻¹ : ℝ) : ℂ) •
        symBox (warmGen (Real.tanh r) δ m) K N := by
  have hG := one_le_warmGain h0 hm
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [ptB, Matrix.of_apply, warmPairRaw, Matrix.sum_apply, Matrix.smul_apply, symBox,
    Matrix.of_apply, smul_eq_mul]
  simp only [gain_conj_apply r _ _ (warmLoss_nonneg h0 hm)]
  by_cases hs : (a : ℕ) + b = a' + b'
  · rw [ite_eq_left hs, ← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Finset.mul_sum, mul_assoc]
    congr 2
    rw [warmGen_eq _ h0 hm, stepGen, symElem_eq_sum, Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun l => if (a : ℕ) + b = a' + b' ∧ l ≤ a ∧ l ≤ a' ∧
        (a' : ℕ) ≤ l + b then gainAmp (warmGain δ m) l (a - l) * gainAmp (warmGain δ m) l (a' - l) *
          lossyElem (Real.tanh r) (warmLoss δ m) (a - l + b) (a - l) (a' - l) else 0) K,
      ← Finset.sum_subset (Finset.range_mono (show (a' : ℕ) + 1 ≤ K from a'.2))]
    · refine Finset.sum_congr rfl fun l hl => ?_
      have hl' : l ≤ a' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [Nat.add_sub_cancel_left]
      by_cases h1 : l ≤ a
      · by_cases h2 : (a' : ℕ) ≤ l + b
        · obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le' h1
          obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hl'
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show j ≤ b by omega)
          rw [ite_eq_left ⟨hs, h1, hl', h2⟩, hi, hj, hk, Nat.add_sub_cancel, Nat.add_sub_cancel,
            Nat.add_sub_cancel_left, gain_term hG]
          rfl
        · rw [ite_eq_right (by omega), Nat.choose_eq_zero_of_lt (show (b : ℕ) < a' - l by omega)]
          simp
      · rw [ite_eq_right (by omega), Nat.choose_eq_zero_of_lt (show (a : ℕ) < l by omega)]
        simp
    · intro l _ hl
      rw [Finset.mem_range] at hl
      rw [ite_eq_right (by omega)]
  · rw [ite_eq_right hs, mul_zero]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [ite_eq_right (fun h => hs h.1), mul_zero, Complex.ofReal_zero]

/-! ## Eigenvalues of the generator and the symplectic eigenvalue -/

private theorem warmGen_isSymm (t δ m : ℝ) : (warmGen t δ m).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [warmGen]

private theorem trace_warmGen (t δ m : ℝ) :
    (warmGen t δ m).trace = (δ * m + t ^ 2 * (δ * (1 + m))) / (1 + δ * m) := by
  rw [warmGen, Matrix.trace_fin_two_of]; ring

/-- The determinant of `warmGen` changes sign exactly at the entanglement threshold
`δ (1 + m) = 1`. -/
theorem det_warmGen (t : ℝ) {δ m : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hm : 0 ≤ m) :
    (warmGen t δ m).det = t ^ 2 * (δ * (1 + m) - 1) / (1 + δ * m) := by
  have hG : 1 + δ * m ≠ 0 := by have := mul_nonneg h0 hm; linarith
  have hq : √(1 - δ) ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
  rw [warmGen, Matrix.det_fin_two_of]
  field_simp
  linear_combination (-(t ^ 2)) * hq

private theorem trace_warmGen_nonneg (t : ℝ) {δ m : ℝ} (h0 : 0 ≤ δ) (hm : 0 ≤ m) :
    0 ≤ (warmGen t δ m).trace := by
  rw [trace_warmGen]; positivity

private theorem tanh_sq_lt_one (r : ℝ) : Real.tanh r ^ 2 < 1 :=
  (sq_lt_one_iff_abs_lt_one _).mpr (abs_lt.mpr ⟨Real.neg_one_lt_tanh r, Real.tanh_lt_one r⟩)

private def warmDisc (t δ m : ℝ) : ℝ :=
  (δ * m + t ^ 2 * (δ * (1 + m))) ^ 2 - 4 * (t ^ 2 * (δ * (1 + m) - 1)) * (1 + δ * m)

private theorem warmDisc_nonneg (t : ℝ) {δ : ℝ} (m : ℝ) (h1 : δ ≤ 1) : 0 ≤ warmDisc t δ m := by
  have h : warmDisc t δ m =
      (δ * m - t ^ 2 * (δ * (1 + m))) ^ 2 + 4 * (t ^ 2 * (1 - δ)) := by
    unfold warmDisc; ring
  have := mul_nonneg (sq_nonneg t) (sub_nonneg.mpr h1)
  rw [h]; positivity

private theorem nuMinus_eq_warm (r : ℝ) {δ m : ℝ} (h1 : δ ≤ 1) :
    (1 - Real.tanh r ^ 2) * nuMinus r δ m =
      1 + δ * m - Real.tanh r ^ 2 * (δ * (1 + m) - 1) - √(warmDisc (Real.tanh r) δ m) := by
  have hc := Real.cosh_pos r
  have hcs := Real.cosh_sq r
  have hq : √(1 - δ) ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
  have hsh : Real.sinh r = Real.tanh r * Real.cosh r := by
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp
  have hct : (1 - Real.tanh r ^ 2) * Real.cosh r ^ 2 = 1 := by
    rw [hsh] at hcs; linear_combination hcs
  have hc2 : Real.cosh (2 * r) = 1 + 2 * (Real.tanh r ^ 2 * Real.cosh r ^ 2) := by
    rw [Real.cosh_two_mul, hsh]; linear_combination hct
  have hs2 : Real.sinh (2 * r) = 2 * Real.tanh r * Real.cosh r ^ 2 := by
    rw [Real.sinh_two_mul, hsh]; ring
  have hroot : √((outVar r δ m - Real.cosh (2 * r)) ^ 2 + 4 * pairCorr r δ ^ 2) =
      2 * Real.cosh r ^ 2 * √(warmDisc (Real.tanh r) δ m) := by
    rw [← Real.sqrt_sq (show 0 ≤ 2 * Real.cosh r ^ 2 by positivity),
      ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [pairCorr, mul_pow, hq, hs2, outVar, hc2, warmDisc]
    linear_combination (-(2 * δ * m * (2 * δ * m + 2 * δ * m *
      ((1 - Real.tanh r ^ 2) * Real.cosh r ^ 2) -
        4 * δ * (Real.tanh r ^ 2 * Real.cosh r ^ 2)))) * hct
  rw [nuMinus, hroot, outVar, hc2]
  linear_combination ((2 - δ) * Real.tanh r ^ 2 - √(warmDisc (Real.tanh r) δ m)) * hct

private theorem warm_eigenvalues (r : ℝ) {δ m : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hm : 0 ≤ m) :
    ∃ μ ν : ℝ, μ + ν = (warmGen (Real.tanh r) δ m).trace ∧
      μ * ν = (warmGen (Real.tanh r) δ m).det ∧ |μ| < 1 ∧ |ν| < 1 ∧
      (1 - μ) * (1 - ν) = (1 - Real.tanh r ^ 2) / (1 + δ * m) ∧
      (1 - |μ|) * (1 - |ν|) =
        (1 - Real.tanh r ^ 2) / (1 + δ * m) * min 1 (nuMinus r δ m) := by
  have hG : 0 < 1 + δ * m := by have := mul_nonneg h0 hm; linarith
  have hW := Real.sq_sqrt (warmDisc_nonneg (Real.tanh r) m h1)
  have hs := Real.sqrt_nonneg (warmDisc (Real.tanh r) δ m)
  have hν := nuMinus_eq_warm r (m := m) h1
  have hνp := nuMinus_pos (r := r) h0 h1 hm
  have ht := sub_pos.mpr (tanh_sq_lt_one r)
  rw [trace_warmGen, det_warmGen _ h0 h1 hm]
  set t := Real.tanh r with htdef
  set w := √(warmDisc t δ m) with hw
  set A := δ * m + t ^ 2 * (δ * (1 + m)) with hA
  have hA0 : 0 ≤ A := by positivity
  have hd : (A + w) / (2 * (1 + δ * m)) * ((A - w) / (2 * (1 + δ * m))) =
      t ^ 2 * (δ * (1 + m) - 1) / (1 + δ * m) := by
    unfold warmDisc at hW
    field_simp
    linear_combination (-1 : ℝ) * hW
  refine ⟨(A + w) / (2 * (1 + δ * m)), (A - w) / (2 * (1 + δ * m)), by field_simp; ring, hd, ?_⟩
  have hF1 : (1 - (A + w) / (2 * (1 + δ * m))) * (1 - (A - w) / (2 * (1 + δ * m))) =
      (1 - t ^ 2) / (1 + δ * m) := by
    have : (1 - (A + w) / (2 * (1 + δ * m))) * (1 - (A - w) / (2 * (1 + δ * m))) =
      1 - A / (1 + δ * m) + (A + w) / (2 * (1 + δ * m)) * ((A - w) / (2 * (1 + δ * m))) := by
        field_simp; ring
    rw [this, hd, hA]; field_simp; ring
  have hF2 : (1 - (A + w) / (2 * (1 + δ * m))) * (1 + (A - w) / (2 * (1 + δ * m))) =
      (1 - t ^ 2) / (1 + δ * m) * nuMinus r δ m := by
    have : (1 - (A + w) / (2 * (1 + δ * m))) * (1 + (A - w) / (2 * (1 + δ * m))) =
      1 - w / (1 + δ * m) - (A + w) / (2 * (1 + δ * m)) * ((A - w) / (2 * (1 + δ * m))) := by
        field_simp; ring
    rw [this, hd, div_mul_eq_mul_div, hν]; field_simp; ring
  have hμ0 : 0 ≤ (A + w) / (2 * (1 + δ * m)) := by positivity
  have hP1 : 0 < (1 - t ^ 2) / (1 + δ * m) := by positivity
  have hP2 := mul_pos hP1 hνp
  have hor := le_total ((A - w) / (2 * (1 + δ * m))) 0
  generalize (A + w) / (2 * (1 + δ * m)) = μ at *
  generalize (A - w) / (2 * (1 + δ * m)) = ν at *
  generalize (1 - t ^ 2) / (1 + δ * m) = P at *
  rw [abs_of_nonneg hμ0]
  rcases hor with h | h
  · rw [abs_of_nonpos h]
    have hμ1 : μ < 1 := by
      by_contra hc; nlinarith
    have hν1 : -ν < 1 := by
      by_contra hc; nlinarith
    have hle : nuMinus r δ m ≤ 1 := by
      by_contra hc
      nlinarith [mul_nonneg (sub_pos.mpr hμ1).le (neg_nonneg.mpr h),
        mul_pos hP1 (sub_pos.mpr (not_le.mp hc))]
    exact ⟨hμ1, hν1, hF1, by rw [min_eq_right hle, ← hF2]; ring⟩
  · rw [abs_of_nonneg h]
    have hμ1 : μ < 1 := by
      by_contra hc; nlinarith
    have hν1 : ν < 1 := by
      by_contra hc; nlinarith
    have hle : 1 ≤ nuMinus r δ m := by
      by_contra hc
      nlinarith [mul_nonneg (sub_pos.mpr hμ1).le h,
        mul_pos hP1 (sub_pos.mpr (not_le.mp hc))]
    exact ⟨hμ1, hν1, hF1, by rw [min_eq_left hle, ← hF1, mul_one]⟩

/-! ## The normalised warm pair and the removal of the cutoffs -/

/-- The truncated squeezed vacuum after mode 1 has passed the thermal loss channel with lost
fraction `δ` and environment occupation `m`, normalised to trace one. Mode 1 is cut off at `K`
and mode 2 at `N`. The cutoff of mode 2 commutes with the channel on mode 1, so this is the
normalised compression of the output for the pair without cutoff. -/
def warmPair (r δ m : ℝ) (K N : ℕ) : Matrix (Fin K × Fin N) (Fin K × Fin N) ℂ :=
  (warmPairRaw r δ m K N).trace⁻¹ • warmPairRaw r δ m K N

private theorem trace_ptB {A B : Type*} [Fintype A] [Fintype B] (ρ : Matrix (A × B) (A × B) ℂ) :
    (ptB ρ).trace = ρ.trace := rfl

private theorem warmGen_diag_nonneg (t : ℝ) {δ m : ℝ} (h0 : 0 ≤ δ) (hm : 0 ≤ m) (s a : ℕ) :
    0 ≤ symElem (warmGen t δ m) s a a :=
  symElem_diag_nonneg (by positivity) _ (by positivity) s a

private theorem trace_warmPairRaw (r : ℝ) {δ m : ℝ} (h0 : 0 ≤ δ) (hm : 0 ≤ m) (K N : ℕ) :
    (warmPairRaw r δ m K N).trace =
      (((∑ n ∈ Finset.range N, (Real.tanh r ^ 2) ^ n)⁻¹ * (1 + δ * m)⁻¹ *
        symBoxTrace (warmGen (Real.tanh r) δ m) K N : ℝ) : ℂ) := by
  rw [← trace_ptB, ptB_warmPairRaw r h0 hm, Matrix.trace_smul, trace_symBox, smul_eq_mul,
    ← Complex.ofReal_mul]

private theorem normSum_pos (t : ℝ) {N : ℕ} (hN : N ≠ 0) :
    0 < ∑ k ∈ Finset.range N, (t ^ 2) ^ k := by
  have h := Finset.single_le_sum (f := fun k => (t ^ 2) ^ k) (fun k _ => by positivity)
    (Finset.mem_range.mpr (Nat.pos_of_ne_zero hN))
  simp only [pow_zero] at h
  linarith

private theorem symBoxTrace_pos {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdiag : ∀ s a, 0 ≤ symElem M s a a) {K N : ℕ} (hK : K ≠ 0) (hN : N ≠ 0) :
    0 < symBoxTrace M K N := by
  have h := Finset.single_le_sum
    (f := fun p : Fin K × Fin N => symElem M (p.1 + p.2) p.1 p.1) (fun p _ => hdiag _ _)
    (Finset.mem_univ (⟨0, Nat.pos_of_ne_zero hK⟩, ⟨0, Nat.pos_of_ne_zero hN⟩))
  have h1 : symElem M 0 0 0 = 1 := by simp [symElem, symPowCoeff]
  simp only [add_zero] at h
  rw [h1] at h
  exact lt_of_lt_of_le one_pos h

private theorem warm_prefactor_pos (r : ℝ) {δ m : ℝ} (h0 : 0 ≤ δ) (hm : 0 ≤ m) {N : ℕ}
    (hN : N ≠ 0) :
    0 < (∑ n ∈ Finset.range N, (Real.tanh r ^ 2) ^ n)⁻¹ * (1 + δ * m)⁻¹ :=
  mul_pos (inv_pos.mpr (normSum_pos _ hN)) (inv_pos.mpr (by positivity))

private theorem ptB_warmPair (r : ℝ) {δ m : ℝ} (h0 : 0 ≤ δ) (hm : 0 ≤ m) {K N : ℕ}
    (hN : N ≠ 0) : ptB (warmPair r δ m K N) =
      (((symBoxTrace (warmGen (Real.tanh r) δ m) K N)⁻¹ : ℝ) : ℂ) •
        symBox (warmGen (Real.tanh r) δ m) K N := by
  have h : ptB (warmPair r δ m K N) =
      (warmPairRaw r δ m K N).trace⁻¹ • ptB (warmPairRaw r δ m K N) := rfl
  have hc := (warm_prefactor_pos r h0 hm hN).ne'
  rw [h, trace_warmPairRaw r h0 hm, ptB_warmPairRaw r h0 hm, smul_smul, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul]
  congr 2
  rw [mul_inv, mul_comm _⁻¹, mul_assoc, inv_mul_cancel₀ hc, mul_one]

/-- The warm pair is a density operator for all nonzero cutoffs. -/
theorem warmPair_isDensityOperator (r : ℝ) {δ m : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hm : 0 ≤ m)
    {K N : ℕ} (hK : K ≠ 0) (hN : N ≠ 0) : IsDensityOperator (warmPair r δ m K N) := by
  have hpos : 0 < (∑ n ∈ Finset.range N, (Real.tanh r ^ 2) ^ n)⁻¹ * (1 + δ * m)⁻¹ *
      symBoxTrace (warmGen (Real.tanh r) δ m) K N :=
    mul_pos (warm_prefactor_pos r h0 hm hN)
      (symBoxTrace_pos (warmGen_diag_nonneg _ h0 hm) hK hN)
  have hraw : (warmPairRaw r δ m K N).PosSemidef :=
    Matrix.posSemidef_sum _ fun l _ => (lossyPair_isDensityOperator r (warmLoss_nonneg h0 hm)
      (warmLoss_le_one h0 h1 hm) hN).1.mul_mul_conjTranspose_same _
  have ht := trace_warmPairRaw r h0 hm K N
  refine ⟨hraw.smul ?_, ?_⟩
  · rw [ht, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr hpos.le)
  · rw [warmPair, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀]
    rw [ht]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'

private theorem tendsto_warm_trace (r : ℝ) {δ m : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hm : 0 ≤ m) :
    Tendsto (fun p : ℕ × ℕ => symBoxTrace (warmGen (Real.tanh r) δ m) p.1 p.2) atTop
      (𝓝 ((1 - Real.tanh r ^ 2) / (1 + δ * m))⁻¹) := by
  obtain ⟨μ, ν, ht, hd, hμ, hν, hF, -⟩ := warm_eigenvalues r h0 h1 hm
  rw [← hF]
  exact tendsto_symBoxTrace (warmGen_isSymm _ _ _) ht hd hμ hν (warmGen_diag_nonneg _ h0 hm)

/-- **The cutoffs lose no weight in the limit**: the trace of the unnormalised output tends to one
when both cutoffs are removed. -/
theorem tendsto_trace_warmPairRaw (r : ℝ) {δ m : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hm : 0 ≤ m) :
    Tendsto (fun p : ℕ × ℕ => (warmPairRaw r δ m p.1 p.2).trace) atTop (𝓝 1) := by
  have ht := sub_pos.mpr (tanh_sq_lt_one r)
  have hG : 0 < 1 + δ * m := by positivity
  have h2 : Tendsto (fun p : ℕ × ℕ => p.2) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_snd
  have hS := ((hasSum_geometric_of_lt_one (sq_nonneg (Real.tanh r))
    (tanh_sq_lt_one r)).tendsto_sum_nat.comp h2).inv₀ (inv_ne_zero ht.ne')
  have h := (hS.mul_const (1 + δ * m)⁻¹).mul (tendsto_warm_trace r h0 h1 hm)
  have hval : (1 - Real.tanh r ^ 2)⁻¹⁻¹ * (1 + δ * m)⁻¹ *
      ((1 - Real.tanh r ^ 2) / (1 + δ * m))⁻¹ = 1 := by field_simp
  rw [hval] at h
  have h' := (Complex.continuous_ofReal.tendsto _).comp h
  rw [Complex.ofReal_one] at h'
  exact h'.congr fun p => (trace_warmPairRaw r h0 hm p.1 p.2).symm

/-- **Trace norm of the partial transpose in a warm environment.** It converges to
`1 / min 1 ν₋`, with `ν₋` the smaller symplectic eigenvalue of the partially transposed covariance
matrix for lost fraction `δ` and environment occupation `m`. -/
theorem tendsto_traceNorm_ptB_warmPair (r : ℝ) {δ m : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (hm : 0 ≤ m) :
    Tendsto (fun p : ℕ × ℕ => traceNorm (ptB (warmPair r δ m p.1 p.2))) atTop
      (𝓝 (min 1 (nuMinus r δ m))⁻¹) := by
  obtain ⟨μ, ν, ht, hd, hμ, hν, hF, hF'⟩ := warm_eigenvalues r h0 h1 hm
  have hP : 0 < (1 - Real.tanh r ^ 2) / (1 + δ * m) :=
    div_pos (sub_pos.mpr (tanh_sq_lt_one r)) (by positivity)
  have hn := tendsto_traceNorm_symBox (warmGen_isSymm (Real.tanh r) δ m) ht hd hμ hν
  have h := ((tendsto_warm_trace r h0 h1 hm).inv₀ (inv_ne_zero hP.ne')).mul hn
  rw [hF', mul_inv, inv_inv, mul_inv_cancel_left₀ hP.ne'] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1, 1)] with p hp
  have hN : p.2 ≠ 0 := Nat.one_le_iff_ne_zero.mp hp.2
  have hK : p.1 ≠ 0 := Nat.one_le_iff_ne_zero.mp hp.1
  rw [ptB_warmPair r h0 hm hN, traceNorm_smul_nonneg]
  exact inv_nonneg.mpr (symBoxTrace_pos (warmGen_diag_nonneg _ h0 hm) hK hN).le

/-- **The covariance matrix formula in a warm environment is a statement about Hilbert space.** The
logarithmic negativity `log₂ ‖ρ^Γ‖₁` of the truncated, normalised output states converges, when both
cutoffs are removed independently, to the value `lossyLogNeg r δ m` computed from the covariance
matrix, for every squeezing, every lost fraction and every environment occupation. -/
theorem tendsto_logNegB_warmPair (r : ℝ) {δ m : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hm : 0 ≤ m) :
    Tendsto (fun p : ℕ × ℕ => logNegB (warmPair r δ m p.1 p.2)) atTop
      (𝓝 (lossyLogNeg r δ m)) := by
  have hν := nuMinus_pos (r := r) h0 h1 hm
  have hmin : 0 < min 1 (nuMinus r δ m) := lt_min one_pos hν
  have h := ((tendsto_traceNorm_ptB_warmPair r h0 h1 hm).log (inv_ne_zero hmin.ne')).div_const
    (Real.log 2)
  have hval : lossyLogNeg r δ m = Real.log (min 1 (nuMinus r δ m))⁻¹ / Real.log 2 := by
    change _ = Real.logb 2 _
    rw [Real.logb_inv, lossyLogNeg]
    rcases le_total 1 (nuMinus r δ m) with h | h
    · rw [min_eq_left h, Real.logb_one, neg_zero, max_eq_left]
      exact neg_nonpos.mpr (Real.logb_nonneg (by norm_num) h)
    · rw [min_eq_right h, max_eq_right]
      exact neg_nonneg.mpr (Real.logb_nonpos (by norm_num) hν.le h)
  rw [hval]
  exact h

/-! ## The threshold at every cutoff -/

private theorem posSemidef_of_traceNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (h : traceNorm A ≤ A.trace.re) : A.PosSemidef := by
  have h1 := traceNorm_hermitian_eq_pos_add_neg hA
  have hs := self_eq_posPart_sub_negPart hA
  have h2 : A.trace.re = (posPart hA).trace.re - (negPart hA).trace.re := by
    rw [← Complex.sub_re, ← Matrix.trace_sub, ← hs]
  have hN := negPart_posSemidef hA
  have hN0 := Complex.le_def.mp hN.trace_nonneg
  have h4 : (negPart hA).trace = 0 := Complex.ext (le_antisymm (by simp; linarith) hN0.1)
    hN0.2.symm
  rw [hN.trace_eq_zero_iff.mp h4, sub_zero] at hs
  rw [hs]
  exact posPart_posSemidef hA

private theorem one_lt_traceNorm_of_minor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (ht : A.trace = 1) (f : Fin 2 → ι)
    (h : (A.submatrix f f).det.re < 0) : 1 < traceNorm A := by
  by_contra hc
  have hp := posSemidef_of_traceNorm_le hA (by rw [ht, Complex.one_re]; exact not_lt.mp hc)
  exact absurd (Complex.le_def.mp (hp.submatrix f).det_nonneg).1 (not_le.mpr h)

private theorem symBox_minor (M : Matrix (Fin 2) (Fin 2) ℝ) {K N : ℕ} (hK : 2 ≤ K) (hN : 2 ≤ N) :
    ((symBox M K N).submatrix ![(⟨0, by omega⟩, ⟨1, by omega⟩), (⟨1, by omega⟩, ⟨0, by omega⟩)]
      ![(⟨0, by omega⟩, ⟨1, by omega⟩), (⟨1, by omega⟩, ⟨0, by omega⟩)]).det = (M.det : ℂ) := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp [symBox, symElem, symPowCoeff, Polynomial.coeff_X, Polynomial.coeff_C]
  ring

/-- **No negativity above the threshold, at every cutoff**: for `δ (1 + m) ≥ 1` the partial
transpose of the truncated state is positive, so its logarithmic negativity is exactly zero. -/
theorem logNegB_warmPair_eq_zero (r : ℝ) {δ m : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hm : 0 ≤ m)
    (h : 1 ≤ δ * (1 + m)) {K N : ℕ} (hK : K ≠ 0) (hN : N ≠ 0) :
    logNegB (warmPair r δ m K N) = 0 := by
  have hd : 0 ≤ (warmGen (Real.tanh r) δ m).det := by
    rw [det_warmGen _ h0 h1 hm]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h)) (by positivity)
  have hp : (ptB (warmPair r δ m K N)).PosSemidef := by
    rw [ptB_warmPair r h0 hm hN]
    exact (posSemidef_symBox (warmGen_isSymm _ _ _) (trace_warmGen_nonneg _ h0 hm) hd K N).smul
      (Complex.zero_le_real.mpr (inv_nonneg.mpr
        (symBoxTrace_pos (warmGen_diag_nonneg _ h0 hm) hK hN).le))
  rw [logNegB, traceNorm_posSemidef hp, trace_ptB,
    (warmPair_isDensityOperator r h0 h1 hm hK hN).2, Complex.one_re, Real.logb_one]

/-- **The threshold is exact at every cutoff.** As soon as both modes keep the occupations `0` and
`1`, the truncated state has positive logarithmic negativity exactly when `δ (1 + m) < 1`, for
every nonzero squeezing. -/
theorem logNegB_warmPair_pos_iff {r δ m : ℝ} (hr : r ≠ 0) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hm : 0 ≤ m)
    {K N : ℕ} (hK : 2 ≤ K) (hN : 2 ≤ N) :
    0 < logNegB (warmPair r δ m K N) ↔ δ * (1 + m) < 1 := by
  constructor
  · intro h
    by_contra hc
    rw [logNegB_warmPair_eq_zero r h0 h1 hm (not_lt.mp hc) (by omega) (by omega)] at h
    exact lt_irrefl _ h
  · intro h
    have hρ := warmPair_isDensityOperator r h0 h1 hm (K := K) (N := N) (by omega) (by omega)
    have ht : Real.tanh r ≠ 0 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_ne_zero (Real.sinh_ne_zero.mpr hr) (Real.cosh_pos r).ne'
    have hd : (warmGen (Real.tanh r) δ m).det < 0 := by
      rw [det_warmGen _ h0 h1 hm]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith))
        (by positivity)
    have hT := symBoxTrace_pos (warmGen_diag_nonneg (Real.tanh r) h0 hm)
      (show K ≠ 0 by omega) (show N ≠ 0 by omega)
    refine Real.logb_pos (by norm_num) (one_lt_traceNorm_of_minor (ptB_isHermitian hρ.1.1)
      ((trace_ptB _).trans hρ.2)
      ![(⟨0, by omega⟩, ⟨1, by omega⟩), (⟨1, by omega⟩, ⟨0, by omega⟩)] ?_)
    rw [ptB_warmPair r h0 hm (by omega), Matrix.submatrix_smul, Pi.smul_apply, Pi.smul_apply,
      Matrix.det_smul, symBox_minor _ hK hN, Fintype.card_fin, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_neg_of_pos_of_neg (by positivity) hd

/-- **Entanglement that survives the limit.** The logarithmic negativities of the truncated states
have a positive limit, when both cutoffs are removed, exactly when `δ (1 + m) < 1`. -/
theorem exists_pos_tendsto_logNegB_warmPair_iff {r δ m : ℝ} (hr : r ≠ 0) (h0 : 0 ≤ δ)
    (h1 : δ ≤ 1) (hm : 0 ≤ m) :
    (∃ E : ℝ, 0 < E ∧ Tendsto (fun p : ℕ × ℕ => logNegB (warmPair r δ m p.1 p.2)) atTop (𝓝 E)) ↔
      δ * (1 + m) < 1 := by
  have h := tendsto_logNegB_warmPair r h0 h1 hm
  rw [← lossyLogNeg_pos_iff hr h0 h1 hm]
  constructor
  · rintro ⟨E, hE, hl⟩
    rwa [← tendsto_nhds_unique hl h]
  · exact fun hE => ⟨_, hE, h⟩

/-! ## Separability above the threshold -/

private theorem pow_of_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] {J U : Matrix ι ι ℝ}
    {e : ι → ℝ} (h : U * star U = 1) (h' : star U * U = 1)
    (hJ : J = U * Matrix.diagonal e * star U) (n : ℕ) :
    J ^ n = U * Matrix.diagonal (fun i => e i ^ n) * star U := by
  induction n with
  | zero => simp [h]
  | succ n ih =>
    rw [pow_succ, ih, hJ]
    calc _ = U * Matrix.diagonal (fun i => e i ^ n) * (star U * U) * Matrix.diagonal e *
          star U := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [h', Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]
        simp only [pow_succ]

/-- Gauss-Laguerre quadrature: a measure on finitely many points `u ≥ 0` with moments `n!`. It is
the spectral measure of a Jacobi matrix in its first basis vector. -/
private theorem exists_quadrature {L : ℕ} (hL : 0 < L) :
    ∃ u w : Fin L → ℝ, (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ w i) ∧
      ∀ n < L, ∑ i, w i * u i ^ n = n.factorial := by
  let B : Matrix (Fin L) (Fin L) ℝ := Matrix.of fun k j =>
    (if k = j then √((j : ℕ) + 1) else 0) + if (k : ℕ) = j + 1 then √((j : ℕ) + 1) else 0
  have hz : ∀ n < L, ∀ j : Fin L, ∑ k, B k j * (n.factorial * n.choose k) =
      √((j : ℕ) + 1) * (n.factorial * (n + 1).choose (j + 1)) := by
    intro n hn j
    simp only [B, Matrix.of_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h2 : ∑ k : Fin L, (if (k : ℕ) = j + 1 then
        √((j : ℕ) + 1) * ((n.factorial : ℝ) * n.choose k) else 0) =
        √((j : ℕ) + 1) * (n.factorial * n.choose (j + 1)) := by
      by_cases hj : (j : ℕ) + 1 < L
      · rw [Finset.sum_eq_single (⟨j + 1, hj⟩ : Fin L)]
        · rw [ite_eq_left rfl]
        · intro k _ hk
          exact ite_eq_right fun h => hk (Fin.ext h)
        · simp
      · rw [Nat.choose_eq_zero_of_lt (show n < j + 1 by omega)]
        rw [Finset.sum_eq_zero]
        · simp
        · intro k _
          have := k.2
          exact ite_eq_right (by omega)
    rw [h2, Nat.choose_succ_succ]
    push_cast; ring
  have hJ : ∀ n : ℕ, ∀ k : Fin L,
      ∑ j, B k j * (√((j : ℕ) + 1) * (n.factorial * (n + 1).choose (j + 1))) =
        ((n + 1).factorial * (n + 1).choose k : ℝ) := by
    intro n k
    have hsq : ∀ j : ℕ, √((j : ℝ) + 1) * √((j : ℝ) + 1) = j + 1 := fun j =>
      Real.mul_self_sqrt (by positivity)
    simp only [B, Matrix.of_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have h2 : ∑ j : Fin L, (if (k : ℕ) = j + 1 then √((j : ℕ) + 1) *
        (√((j : ℕ) + 1) * ((n.factorial : ℝ) * (n + 1).choose (j + 1))) else 0) =
        k * (n.factorial * (n + 1).choose k) := by
      have hk := k.2
      rcases Nat.eq_zero_or_pos (k : ℕ) with h | h
      · rw [h, Nat.cast_zero, zero_mul]
        exact Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)
      · rw [Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin L)]
        · rw [ite_eq_left (by simp only; omega), ← mul_assoc, hsq]
          simp only
          rw [Nat.sub_add_cancel h]
          congr 1
          exact_mod_cast Nat.sub_add_cancel h
        · intro j _ hj
          exact ite_eq_right fun h' => hj (Fin.ext (by simp only; omega))
        · simp
    have h3 : ((n + 1).choose (k + 1) : ℝ) * (k + 1) + (n + 1).choose k * k =
        (n + 1).choose k * (n + 1) := by
      by_cases hk : (k : ℕ) ≤ n + 1
      · have h4 := Nat.choose_succ_right_eq (n + 1) k
        have h5 : ((n + 1).choose (k + 1) : ℝ) * ((k : ℕ) + 1) =
            (n + 1).choose k * ((n + 1 : ℕ) - (k : ℕ)) := by
          rw [← Nat.cast_sub hk]; exact_mod_cast h4
        push_cast at h5
        linear_combination h5
      · rw [Nat.choose_eq_zero_of_lt (show n + 1 < k by omega),
          Nat.choose_eq_zero_of_lt (show n + 1 < k + 1 by omega)]
        simp
    rw [h2, ← mul_assoc, hsq, Nat.factorial_succ]
    push_cast
    linear_combination (n.factorial : ℝ) * h3
  have hpow : ∀ n < L, ∀ k : Fin L,
      ((B * Bᵀ) ^ n) k ⟨0, hL⟩ = n.factorial * n.choose k := by
    intro n
    induction n with
    | zero =>
      intro _ k
      rw [pow_zero, Matrix.one_apply]
      by_cases hk : (k : ℕ) = 0
      · rw [ite_eq_left (Fin.ext hk), hk]; simp
      · rw [ite_eq_right fun h => hk (congrArg Fin.val h),
          Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]
        simp
    | succ n ih =>
      intro hn k
      rw [pow_succ', Matrix.mul_assoc, Matrix.mul_apply, ← hJ n k]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hz n (by omega) j, Matrix.mul_apply]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [ih (by omega), Matrix.transpose_apply]
  have hP : (B * Bᵀ).PosSemidef := by
    have h := Matrix.posSemidef_self_mul_conjTranspose B
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hU := Unitary.coe_star_mul_self hP.isHermitian.eigenvectorUnitary
  have hS := hP.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hS
  have hS' : B * Bᵀ = (hP.isHermitian.eigenvectorUnitary : Matrix (Fin L) (Fin L) ℝ) *
      Matrix.diagonal hP.isHermitian.eigenvalues *
        star (hP.isHermitian.eigenvectorUnitary : Matrix (Fin L) (Fin L) ℝ) := hS
  have hpow' : ∀ n, (B * Bᵀ) ^ n =
      (hP.isHermitian.eigenvectorUnitary : Matrix (Fin L) (Fin L) ℝ) *
        Matrix.diagonal (fun i => hP.isHermitian.eigenvalues i ^ n) *
          star (hP.isHermitian.eigenvectorUnitary : Matrix (Fin L) (Fin L) ℝ) :=
    pow_of_diagonal (Unitary.coe_mul_star_self _) hU hS'
  refine ⟨hP.isHermitian.eigenvalues, fun i =>
    (hP.isHermitian.eigenvectorUnitary : Matrix (Fin L) (Fin L) ℝ) ⟨0, hL⟩ i ^ 2,
    hP.eigenvalues_nonneg, fun i => sq_nonneg _, fun n hn => ?_⟩
  have h := hpow n hn ⟨0, hL⟩
  rw [hpow', Matrix.mul_apply] at h
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_one] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal, Matrix.star_apply, star_trivial]
  ring

private theorem exists_design {L : ℕ} (hL : 0 < L) :
    ∃ (z : Fin L × Fin L → ℂ) (w : Fin L × Fin L → ℝ), (∀ i, 0 ≤ w i) ∧
      ∀ c < L, ∀ c' < L, ∑ i, (w i : ℂ) * (z i ^ c * star (z i) ^ c') =
        if c = c' then (c.factorial : ℂ) else 0 := by
  obtain ⟨u, w, hu, hw, hm⟩ := exists_quadrature hL
  have hζ := Complex.isPrimitiveRoot_exp L hL.ne'
  set ζ := Complex.exp (2 * Real.pi * Complex.I / L) with hζdef
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hnorm : ζ * star ζ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      hζ.norm'_eq_one hL.ne']
    simp
  have hsum : ∀ c < L, ∀ c' < L, ∑ q : Fin L, (ζ ^ c * star ζ ^ c') ^ (q : ℕ) =
      if c = c' then (L : ℂ) else 0 := by
    intro c hc c' hc'
    split_ifs with h
    · subst h
      rw [← mul_pow, hnorm]; simp
    · have hne : ζ ^ c * star ζ ^ c' ≠ 1 := by
        intro h1
        apply h
        refine hζ.pow_inj hc hc' ?_
        calc ζ ^ c = ζ ^ c * star ζ ^ c' * ζ ^ c' := by
              rw [mul_assoc, ← mul_pow, mul_comm (star ζ), hnorm, one_pow, mul_one]
          _ = ζ ^ c' := by rw [h1, one_mul]
      have hone : (ζ ^ c * star ζ ^ c') ^ L = 1 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm c, mul_comm c', pow_mul, pow_mul, ← star_pow,
          hζ.pow_eq_one]
        simp
      have hg := geom_sum_mul (ζ ^ c * star ζ ^ c') L
      rw [hone, sub_self] at hg
      rw [Fin.sum_univ_eq_sum_range (fun q => (ζ ^ c * star ζ ^ c') ^ q)]
      exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hne)
  refine ⟨fun i => (√(u i.1) : ℂ) * ζ ^ (i.2 : ℕ), fun i => w i.1 / L,
    fun i => div_nonneg (hw _) (Nat.cast_nonneg _), fun c hc c' hc' => ?_⟩
  have hterm : ∀ i q : Fin L, ((w i / L : ℝ) : ℂ) * (((√(u i) : ℂ) * ζ ^ (q : ℕ)) ^ c *
      star ((√(u i) : ℂ) * ζ ^ (q : ℕ)) ^ c') =
      (w i : ℂ) / L * (√(u i) : ℂ) ^ (c + c') * (ζ ^ c * star ζ ^ c') ^ (q : ℕ) := fun i q => by
    rw [star_mul', star_pow, Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  rw [Fintype.sum_prod_type]
  simp only [hterm, ← Finset.mul_sum, hsum c hc c' hc']
  split_ifs with h
  · subst h
    have h2 : ∀ i, (w i : ℂ) / L * (√(u i) : ℂ) ^ (c + c) * L = ((w i * u i ^ c : ℝ) : ℂ) := by
      intro i
      rw [← Complex.ofReal_pow, ← two_mul, pow_mul, Real.sq_sqrt (hu i)]
      push_cast
      field_simp
    rw [Finset.sum_congr rfl fun i _ => h2 i, ← Complex.ofReal_sum, hm c hc,
      Complex.ofReal_natCast]
  · simp

/-- Fock amplitudes `vᵃ / √(a!)`, `a < K`, of the coherent state of amplitude `v`, without the
factor `exp (-|v|² / 2)`. -/
def cohVec (K : ℕ) (v : ℂ) : Fin K → ℂ := fun a => v ^ (a : ℕ) / (√((a : ℕ).factorial) : ℝ)

/-- The operator `|v⟩⟨v|` of the truncated, unnormalised coherent state. -/
def cohProj (K : ℕ) (v : ℂ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.vecMulVec (cohVec K v) (star (cohVec K v))

private theorem cohProj_trace_pos {K : ℕ} (hK : K ≠ 0) (v : ℂ) :
    ∃ x : ℝ, 0 < x ∧ (cohProj K v).trace = x := by
  refine ⟨∑ a, ‖cohVec K v a‖ ^ 2, ?_, ?_⟩
  · have h := Finset.single_le_sum (f := fun a => ‖cohVec K v a‖ ^ 2) (fun a _ => sq_nonneg _)
      (Finset.mem_univ (⟨0, Nat.pos_of_ne_zero hK⟩ : Fin K))
    refine lt_of_lt_of_le ?_ h
    simp [cohVec]
  · rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.diag_apply, cohProj, Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem cohProj_transpose (K : ℕ) (v : ℂ) : (cohProj K v)ᵀ = cohProj K (star v) := by
  ext a b
  simp only [cohProj, Matrix.transpose_apply, Matrix.vecMulVec_apply, Pi.star_apply, cohVec,
    Complex.star_def, map_div₀, map_pow, Complex.conj_ofReal, Complex.conj_conj]
  ring

private theorem cohPow_expand (p q c : ℝ) (z z' : ℂ) (a b : ℕ) :
    ((p : ℂ) * z) ^ a * ((q : ℂ) * z + c * z') ^ b = ∑ k ∈ Finset.range (a + b + 1),
      (symPowCoeff (a + b) !![p, 0; q, c] a k : ℂ) * (z ^ k * z' ^ (a + b - k)) := by
  have hβ : ∀ k, symPowCoeff (a + b) !![p, 0; q, c] a k =
      if a ≤ k then p ^ a * (b.choose (k - a) * q ^ (k - a) * c ^ (b - (k - a))) else 0 := by
    intro k
    have h : symPowCoeff (a + b) !![p, 0; q, c] a k = (Polynomial.C (p ^ a) * (Polynomial.X ^ a *
        (Polynomial.C q * Polynomial.X + Polynomial.C c) ^ b)).coeff k := by
      simp [symPowCoeff, mul_pow, mul_assoc]
    rw [h, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs
    · rw [coeff_linear_pow]
    · rw [mul_zero]
  rw [add_assoc, Finset.sum_range_add, Finset.sum_eq_zero, zero_add, add_pow, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hβ, ite_eq_left (Nat.le_add_right a k), Nat.add_sub_cancel_left,
      show a + b - (a + k) = b - k by omega]
    push_cast
    ring
  · intro k hk
    rw [hβ, ite_eq_right (by have := Finset.mem_range.mp hk; omega)]
    simp

private theorem symElem_gram (p q c : ℝ) {a b a' b' : ℕ} (hs : a + b = a' + b') :
    symElem (!![p, 0; q, c] * !![p, 0; q, c]ᵀ) (a + b) a a' =
      (∑ k ∈ Finset.range (a + b + 1), symPowCoeff (a + b) !![p, 0; q, c] a k *
        symPowCoeff (a + b) !![p, 0; q, c] a' k * (k.factorial * (a + b - k).factorial)) /
          (√a.factorial * √b.factorial * (√a'.factorial * √b'.factorial)) := by
  set B : Matrix (Fin 2) (Fin 2) ℝ := !![p, 0; q, c]
  have h : symElem (B * Bᵀ) (a + b) a a' = (symPow (a + b) B * (symPow (a + b) B)ᵀ)
      ⟨a, by omega⟩ ⟨a', by omega⟩ := by
    rw [← symPow_transpose, ← symPow_mul]; rfl
  have hch : ∀ i j : ℕ, √((i + j).choose i : ℝ) * (√i.factorial * √j.factorial) =
      √(i + j).factorial := fun i j => by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (Nat.cast_nonneg _)]
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
    rw [Nat.add_sub_cancel_left, mul_assoc] at this
    exact_mod_cast congrArg (fun n : ℕ => √(n : ℝ)) this
  have h1 := hch a b
  have h2 := hch a' b'
  rw [← hs] at h2
  have hp : ∀ n : ℕ, 0 < √(n.factorial : ℝ) := fun n =>
    Real.sqrt_pos.mpr (by exact_mod_cast n.factorial_pos)
  have hD : 0 < √(a.factorial : ℝ) * √b.factorial * (√a'.factorial * √b'.factorial) :=
    mul_pos (mul_pos (hp _) (hp _)) (mul_pos (hp _) (hp _))
  rw [h, Matrix.mul_apply, eq_div_iff hD.ne', Finset.sum_mul,
    ← Fin.sum_univ_eq_sum_range (fun k => symPowCoeff (a + b) B a k *
      symPowCoeff (a + b) B a' k * (k.factorial * (a + b - k).factorial)) (a + b + 1)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (k : ℕ) ≤ a + b := Nat.lt_succ_iff.mp k.2
  have h3 : ((a + b).choose k : ℝ) * (k : ℕ).factorial * (a + b - k).factorial =
      (a + b).factorial := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have h4 := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) ((a + b).choose k))
  have h5 := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) (a + b).factorial)
  have h6 : √((a + b).choose k : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos hk)).ne'
  simp only [Matrix.transpose_apply, symPow, Matrix.of_apply]
  rw [div_mul_div_comm, h4, div_mul_eq_mul_div, div_eq_iff (by rw [← h4]; exact mul_ne_zero h6 h6)]
  generalize symPowCoeff (a + b) B a k = x
  generalize symPowCoeff (a + b) B a' k = y
  calc _ = x * y * ((√((a + b).choose a : ℝ) * (√a.factorial * √b.factorial)) *
        (√((a + b).choose a' : ℝ) * (√a'.factorial * √b'.factorial))) := by ring
    _ = x * y * (((a + b).choose k : ℝ) * (k : ℕ).factorial * (a + b - k).factorial) := by
        rw [h1, h2, h5, h3]
    _ = _ := by ring

private theorem exists_cohProj_symBox (p q c : ℝ) (K N : ℕ) :
    ∃ (n : ℕ) (w : Fin n → ℝ) (ψ φ : Fin n → ℂ), (∀ i, 0 ≤ w i) ∧
      symBox (!![p, 0; q, c] * !![p, 0; q, c]ᵀ) K N =
        ∑ i, (w i : ℂ) • (cohProj K (ψ i) ⊗ₖ cohProj N (φ i)) := by
  obtain ⟨z, w, hw, hz⟩ := exists_design (show 0 < K + N + 1 by omega)
  let e := (Fintype.equivFin ((Fin (K + N + 1) × Fin (K + N + 1)) ×
    (Fin (K + N + 1) × Fin (K + N + 1)))).symm
  refine ⟨_, fun i => w (e i).1 * w (e i).2, fun i => p * z (e i).1,
    fun i => q * z (e i).1 + c * z (e i).2, fun i => mul_nonneg (hw _) (hw _), ?_⟩
  rw [e.sum_comp (fun x => ((w x.1 * w x.2 : ℝ) : ℂ) •
    (cohProj K (p * z x.1) ⊗ₖ cohProj N (q * z x.1 + c * z x.2)))]
  ext ⟨a, b⟩ ⟨a', b'⟩
  set B : Matrix (Fin 2) (Fin 2) ℝ := !![p, 0; q, c] with hB
  have hent : ∀ x : (Fin (K + N + 1) × Fin (K + N + 1)) × (Fin (K + N + 1) × Fin (K + N + 1)),
      (((w x.1 * w x.2 : ℝ) : ℂ) • (cohProj K (p * z x.1) ⊗ₖ cohProj N (q * z x.1 + c * z x.2)))
        (a, b) (a', b') =
      (∑ k ∈ Finset.range ((a : ℕ) + b + 1), ∑ k' ∈ Finset.range ((a' : ℕ) + b' + 1),
        (symPowCoeff (a + b) B a k * symPowCoeff (a' + b') B a' k' : ℂ) *
          (((w x.1 : ℂ) * (z x.1 ^ k * star (z x.1) ^ k')) *
            ((w x.2 : ℂ) * (z x.2 ^ ((a : ℕ) + b - k) * star (z x.2) ^ ((a' : ℕ) + b' - k'))))) /
        ((√(a : ℕ).factorial * √(b : ℕ).factorial *
          (√(a' : ℕ).factorial * √(b' : ℕ).factorial) : ℝ) : ℂ) := by
    intro x
    have h1 := cohPow_expand p q c (z x.1) (z x.2) a b
    have h2 := congrArg star (cohPow_expand p q c (z x.1) (z x.2) a' b')
    rw [star_sum] at h2
    have h3 : (((w x.1 * w x.2 : ℝ) : ℂ) •
        (cohProj K (p * z x.1) ⊗ₖ cohProj N (q * z x.1 + c * z x.2))) (a, b) (a', b') =
        (w x.1 * w x.2 : ℂ) * ((((p : ℂ) * z x.1) ^ (a : ℕ) *
          ((q : ℂ) * z x.1 + c * z x.2) ^ (b : ℕ)) *
          star (((p : ℂ) * z x.1) ^ (a' : ℕ) * ((q : ℂ) * z x.1 + c * z x.2) ^ (b' : ℕ))) /
        ((√(a : ℕ).factorial * √(b : ℕ).factorial *
          (√(a' : ℕ).factorial * √(b' : ℕ).factorial) : ℝ) : ℂ) := by
      rw [Matrix.smul_apply, Matrix.kroneckerMap_apply, cohProj, cohProj, Matrix.vecMulVec_apply,
        Matrix.vecMulVec_apply]
      simp only [Pi.star_apply, cohVec, Complex.star_def, map_div₀, map_mul, map_pow,
        Complex.conj_ofReal, smul_eq_mul]
      push_cast
      rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, ← mul_div_assoc]
      congr 1 <;> ring
    rw [h3, h1, h2, Finset.sum_mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    simp only [star_mul', star_pow, Complex.star_def, Complex.conj_ofReal]
    ring
  rw [Matrix.sum_apply, Finset.sum_congr rfl fun x _ => hent x, ← Finset.sum_div,
    Finset.sum_comm]
  have hin : ∀ k ∈ Finset.range ((a : ℕ) + b + 1), ∑ x : (Fin (K + N + 1) × Fin (K + N + 1)) ×
      (Fin (K + N + 1) × Fin (K + N + 1)), ∑ k' ∈ Finset.range ((a' : ℕ) + b' + 1),
        (symPowCoeff (a + b) B a k * symPowCoeff (a' + b') B a' k' : ℂ) *
          (((w x.1 : ℂ) * (z x.1 ^ k * star (z x.1) ^ k')) *
            ((w x.2 : ℂ) * (z x.2 ^ ((a : ℕ) + b - k) * star (z x.2) ^ ((a' : ℕ) + b' - k')))) =
      if (a : ℕ) + b = a' + b' then ((symPowCoeff (a + b) B a k * symPowCoeff (a + b) B a' k *
        (k.factorial * ((a : ℕ) + b - k).factorial) : ℝ) : ℂ) else 0 := by
    intro k hk
    have hk1 := Finset.mem_range.mp hk
    have ha := a.2
    have hb := b.2
    have ha' := a'.2
    have hb' := b'.2
    rw [Finset.sum_comm]
    have hin' : ∀ k' ∈ Finset.range ((a' : ℕ) + b' + 1), ∑ x : (Fin (K + N + 1) ×
        Fin (K + N + 1)) × (Fin (K + N + 1) × Fin (K + N + 1)),
        (symPowCoeff (a + b) B a k * symPowCoeff (a' + b') B a' k' : ℂ) *
          (((w x.1 : ℂ) * (z x.1 ^ k * star (z x.1) ^ k')) *
            ((w x.2 : ℂ) * (z x.2 ^ ((a : ℕ) + b - k) * star (z x.2) ^ ((a' : ℕ) + b' - k')))) =
        (symPowCoeff (a + b) B a k * symPowCoeff (a' + b') B a' k' : ℂ) *
          ((if k = k' then (k.factorial : ℂ) else 0) *
            if (a : ℕ) + b - k = a' + b' - k' then (((a : ℕ) + b - k).factorial : ℂ) else 0) := by
      intro k' hk'
      have hk2 := Finset.mem_range.mp hk'
      rw [← Finset.mul_sum, Fintype.sum_prod_type, ← hz k (by omega) k' (by omega),
        ← hz ((a : ℕ) + b - k) (by omega) ((a' : ℕ) + b' - k') (by omega), Finset.sum_mul_sum]
    rw [Finset.sum_congr rfl hin']
    split_ifs with hs
    · rw [Finset.sum_eq_single k]
      · rw [ite_eq_left rfl, ite_eq_left (by omega), ← hs]; push_cast; ring
      · intro k' _ hk'
        rw [ite_eq_right (Ne.symm hk')]; simp
      · intro h
        exact absurd (Finset.mem_range.mpr (by omega)) h
    · refine Finset.sum_eq_zero fun k' hk' => ?_
      have hk2 := Finset.mem_range.mp hk'
      by_cases h : k = k'
      · rw [ite_eq_right (show ¬(a : ℕ) + b - k = a' + b' - k' by omega)]; simp
      · rw [ite_eq_right h]; simp
  rw [Finset.sum_congr rfl hin, symBox, Matrix.of_apply]
  simp only
  split_ifs with hs
  · rw [hB, symElem_gram p q c hs]
    push_cast
    rfl
  · simp

private theorem exists_cholesky {g x y : ℝ} (hg : 0 ≤ g) (hy : 0 ≤ y) (h : 0 ≤ g * y - x * x) :
    ∃ p q c : ℝ, !![g, x; x, y] = !![p, 0; q, c] * !![p, 0; q, c]ᵀ := by
  have hmul : ∀ p q c : ℝ, !![p, 0; q, c] * !![p, 0; q, c]ᵀ =
      !![p * p, p * q; p * q, q * q + c * c] := fun p q c => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  rcases hg.eq_or_lt with h0 | h0
  · subst h0
    have hx : x = 0 := by nlinarith [mul_self_nonneg x]
    refine ⟨0, 0, √y, ?_⟩
    rw [hmul, Real.mul_self_sqrt hy, hx]
    simp
  · have hs := Real.mul_self_sqrt hg
    have hp : √g ≠ 0 := (Real.sqrt_pos.mpr h0).ne'
    have hr : 0 ≤ y - x * x / g := by
      rw [sub_nonneg, div_le_iff₀ h0]; linarith
    refine ⟨√g, x / √g, √(y - x * x / g), ?_⟩
    rw [hmul, Real.mul_self_sqrt hr, hs, div_mul_div_comm, hs, mul_div_cancel₀ _ hp]
    congr 1
    simp

/-- **Separable decomposition above the threshold.** For `δ (1 + m) ≥ 1` the output of the
thermal loss channel on the squeezed vacuum is, at every pair of cutoffs, a finite mixture with
nonnegative weights of products of truncated coherent states. The mixture depends on the cutoffs. -/
theorem warmPairRaw_eq_sum_cohProj (r : ℝ) {δ m : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hm : 0 ≤ m)
    (h : 1 ≤ δ * (1 + m)) (K N : ℕ) :
    ∃ (n : ℕ) (w : Fin n → ℝ) (ψ φ : Fin n → ℂ), (∀ i, 0 ≤ w i) ∧
      warmPairRaw r δ m K N = ∑ i, (w i : ℂ) • (cohProj K (ψ i) ⊗ₖ cohProj N (φ i)) := by
  have hd : 0 ≤ (warmGen (Real.tanh r) δ m).det := by
    rw [det_warmGen _ h0 h1 hm]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h)) (by positivity)
  rw [warmGen, Matrix.det_fin_two_of] at hd
  obtain ⟨p, q, c, hM⟩ := exists_cholesky (by positivity) (by positivity) hd
  obtain ⟨n, w, ψ, φ, hw, hS⟩ := exists_cohProj_symBox p q c K N
  have hc : 0 ≤ (∑ n ∈ Finset.range N, (Real.tanh r ^ 2) ^ n)⁻¹ * (1 + δ * m)⁻¹ :=
    mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg fun _ _ => by positivity)) (by positivity)
  refine ⟨n, fun i => (∑ n ∈ Finset.range N, (Real.tanh r ^ 2) ^ n)⁻¹ * (1 + δ * m)⁻¹ * w i, ψ,
    fun i => star (φ i), fun i => mul_nonneg hc (hw i), ?_⟩
  ext ⟨a, b⟩ ⟨a', b'⟩
  have h2 : warmPairRaw r δ m K N (a, b) (a', b') =
      ptB (warmPairRaw r δ m K N) (a, b') (a', b) := rfl
  rw [h2, ptB_warmPairRaw r h0 hm, warmGen, hM, hS, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply,
    ← cohProj_transpose, Matrix.transpose_apply, smul_eq_mul, smul_eq_mul]
  push_cast
  ring

private theorem isSeparableState_of_sum {n d : ℕ} {w : Fin n → ℝ}
    {A B : Fin n → Matrix (Fin d) (Fin d) ℂ} (hw : ∀ i, 0 ≤ w i) (hA : ∀ i, (A i).PosSemidef)
    (hB : ∀ i, (B i).PosSemidef) (hA' : ∀ i, ∃ x : ℝ, 0 < x ∧ (A i).trace = x)
    (hB' : ∀ i, ∃ x : ℝ, 0 < x ∧ (B i).trace = x) {ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hρ : ρ = ∑ i, (w i : ℂ) • (A i ⊗ₖ B i)) (ht : ρ.trace = 1) : IsSeparableState ρ := by
  choose x hx hxA using hA'
  choose y hy hyB using hB'
  have hden : ∀ {X : Matrix (Fin d) (Fin d) ℂ} {v : ℝ}, X.PosSemidef → 0 < v → X.trace = v →
      IsDensityOperator (((v⁻¹ : ℝ) : ℂ) • X) := fun hX hv hXv =>
    ⟨hX.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hv.le)), by
      rw [Matrix.trace_smul, hXv, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hv.ne',
        Complex.ofReal_one]⟩
  refine ⟨n, fun i => w i * (x i * y i), fun i => (((x i)⁻¹ : ℝ) : ℂ) • A i,
    fun i => (((y i)⁻¹ : ℝ) : ℂ) • B i, fun i => mul_nonneg (hw i) (mul_pos (hx i) (hy i)).le, ?_,
    fun i => hden (hA i) (hx i) (hxA i), fun i => hden (hB i) (hy i) (hyB i), ?_⟩
  · rw [hρ, Matrix.trace_sum] at ht
    simp only [Matrix.trace_smul, Matrix.trace_kronecker, hxA, hyB, smul_eq_mul] at ht
    exact_mod_cast ht
  · rw [hρ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, smul_smul]
    congr 1
    have h1 := (hx i).ne'
    have h2 := (hy i).ne'
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    field_simp

private theorem ptB_posSemidef_of_isSeparableState {d : ℕ}
    {ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (h : IsSeparableState ρ) :
    (ptB ρ).PosSemidef := by
  obtain ⟨n, p, α, β, hp, -, hα, hβ, rfl⟩ := h
  have h1 : ptB (∑ i, (p i : ℂ) • (α i ⊗ₖ β i)) = ∑ i, (p i : ℂ) • (α i ⊗ₖ (β i)ᵀ) := by
    rw [ptB_sum]; rfl
  rw [h1]
  exact Matrix.posSemidef_sum _ fun i _ =>
    ((hα i).1.kronecker (hβ i).1.transpose).smul (Complex.zero_le_real.mpr (hp i))

/-- **The separability criterion for the pair in a warm environment.** For every nonzero squeezing
and every cutoff that keeps the occupations `0` and `1`, the truncated output state is separable
exactly when `δ (1 + m) ≥ 1`. On this family zero logarithmic negativity means separable. -/
theorem isSeparableState_warmPair_iff {r δ m : ℝ} (hr : r ≠ 0) (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (hm : 0 ≤ m) {N : ℕ} (hN : 2 ≤ N) :
    IsSeparableState (warmPair r δ m N N) ↔ 1 ≤ δ * (1 + m) := by
  have hN0 : N ≠ 0 := by omega
  have hρ := warmPair_isDensityOperator r h0 h1 hm hN0 hN0
  constructor
  · intro h
    by_contra hc
    have hpos := (logNegB_warmPair_pos_iff hr h0 h1 hm hN hN).mpr (not_le.mp hc)
    rw [logNegB, traceNorm_posSemidef (ptB_posSemidef_of_isSeparableState h), trace_ptB, hρ.2,
      Complex.one_re, Real.logb_one] at hpos
    exact lt_irrefl _ hpos
  · intro h
    obtain ⟨n, w, ψ, φ, hw, hS⟩ := warmPairRaw_eq_sum_cohProj r h0 h1 hm h N N
    have hT : 0 < (∑ n ∈ Finset.range N, (Real.tanh r ^ 2) ^ n)⁻¹ * (1 + δ * m)⁻¹ *
        symBoxTrace (warmGen (Real.tanh r) δ m) N N :=
      mul_pos (warm_prefactor_pos r h0 hm hN0)
        (symBoxTrace_pos (warmGen_diag_nonneg _ h0 hm) hN0 hN0)
    have htr := trace_warmPairRaw r h0 hm N N
    generalize (∑ n ∈ Finset.range N, (Real.tanh r ^ 2) ^ n)⁻¹ * (1 + δ * m)⁻¹ *
      symBoxTrace (warmGen (Real.tanh r) δ m) N N = T at hT htr
    refine isSeparableState_of_sum (w := fun i => T⁻¹ * w i) (A := fun i => cohProj N (ψ i))
      (B := fun i => cohProj N (φ i)) (fun i => mul_nonneg (inv_nonneg.mpr hT.le) (hw i))
      (fun i => Matrix.posSemidef_vecMulVec_self_star _)
      (fun i => Matrix.posSemidef_vecMulVec_self_star _)
      (fun i => cohProj_trace_pos hN0 _) (fun i => cohProj_trace_pos hN0 _) ?_ hρ.2
    rw [warmPair, htr, hS, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, Complex.ofReal_mul, Complex.ofReal_inv]

/-! ## Loss on both modes: covariance matrix -/

/-- Covariance matrix of the squeezed pair after mode `i` has lost the fraction `δᵢ` to an
environment of mean occupation `mᵢ`. -/
def twoLossCov (r δ₁ δ₂ m₁ m₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![√(1 - δ₁), √(1 - δ₁), √(1 - δ₂), √(1 - δ₂)] * pairCov r *
      (Matrix.diagonal ![√(1 - δ₁), √(1 - δ₁), √(1 - δ₂), √(1 - δ₂)]).transpose +
    Matrix.diagonal ![δ₁ * (2 * m₁ + 1), δ₁ * (2 * m₁ + 1), δ₂ * (2 * m₂ + 1), δ₂ * (2 * m₂ + 1)]

/-- Partial transpose of `twoLossCov`: the momentum of mode 2 is reversed. -/
def ptTwoLossCov (r δ₁ δ₂ m₁ m₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, 1, 1, -1] * twoLossCov r δ₁ δ₂ m₁ m₂ * Matrix.diagonal ![1, 1, 1, -1]

/-- Correlation between the two modes after loss on both. -/
def twoLossCorr (r δ₁ δ₂ : ℝ) : ℝ := √(1 - δ₁) * √(1 - δ₂) * Real.sinh (2 * r)

/-- The partially transposed covariance matrix after loss on both modes, entry by entry. The
variances are those of one mode, `LossyPairEntanglement.outVar`. -/
theorem ptTwoLossCov_eq {δ₁ δ₂ : ℝ} (r m₁ m₂ : ℝ) (h1 : δ₁ ≤ 1) (h2 : δ₂ ≤ 1) :
    ptTwoLossCov r δ₁ δ₂ m₁ m₂ =
      !![outVar r δ₁ m₁, 0, twoLossCorr r δ₁ δ₂, 0;
         0, outVar r δ₁ m₁, 0, twoLossCorr r δ₁ δ₂;
         twoLossCorr r δ₁ δ₂, 0, outVar r δ₂ m₂, 0;
         0, twoLossCorr r δ₁ δ₂, 0, outVar r δ₂ m₂] := by
  have hs1 : √(1 - δ₁) * √(1 - δ₁) = 1 - δ₁ := Real.mul_self_sqrt (by linarith)
  have hs2 : √(1 - δ₂) * √(1 - δ₂) = 1 - δ₂ := Real.mul_self_sqrt (by linarith)
  rw [ptTwoLossCov, twoLossCov, pairCov_eq, Matrix.diagonal_transpose]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.add_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [outVar, twoLossCorr] <;>
    first
      | ring1
      | linear_combination Real.cosh (2 * r) * hs1
      | linear_combination Real.cosh (2 * r) * hs2

/-- Smaller symplectic eigenvalue of `ptTwoLossCov`; see `charpoly_ptTwoLossCov`. -/
def twoLossNuMinus (r δ₁ δ₂ m₁ m₂ : ℝ) : ℝ :=
  ((outVar r δ₁ m₁ + outVar r δ₂ m₂) -
    √((outVar r δ₁ m₁ - outVar r δ₂ m₂) ^ 2 + 4 * twoLossCorr r δ₁ δ₂ ^ 2)) / 2

/-- Larger symplectic eigenvalue of `ptTwoLossCov`; see `charpoly_ptTwoLossCov`. -/
def twoLossNuPlus (r δ₁ δ₂ m₁ m₂ : ℝ) : ℝ :=
  ((outVar r δ₁ m₁ + outVar r δ₂ m₂) +
    √((outVar r δ₁ m₁ - outVar r δ₂ m₂) ^ 2 + 4 * twoLossCorr r δ₁ δ₂ ^ 2)) / 2

private theorem charpoly_standard {a b c u v : ℝ} (ha : u + v = a + b)
    (hm : u * v = a * b - c ^ 2) :
    (Complex.I • (symplecticForm *
      !![a, 0, c, 0; 0, a, 0, c; c, 0, b, 0; 0, c, 0, b]).map Complex.ofReal).charpoly =
      (Polynomial.X - Polynomial.C (u : ℂ)) * (Polynomial.X + Polynomial.C (u : ℂ)) *
        ((Polynomial.X - Polynomial.C (v : ℂ)) * (Polynomial.X + Polynomial.C (v : ℂ))) := by
  have hM : Complex.I • (symplecticForm *
      !![a, 0, c, 0; 0, a, 0, c; c, 0, b, 0; 0, c, 0, b]).map Complex.ofReal =
      !![0, Complex.I * a, 0, Complex.I * c;
         -(Complex.I * a), 0, -(Complex.I * c), 0;
         0, Complex.I * c, 0, Complex.I * b;
         -(Complex.I * c), 0, -(Complex.I * b), 0] := by
    ext i j
    rw [Matrix.smul_apply, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [symplecticForm]
  have hadd := congrArg (fun x : ℝ => Polynomial.C (x : ℂ)) ha
  have hmul := congrArg (fun x : ℝ => Polynomial.C (x : ℂ)) hm
  have hI : (Polynomial.C Complex.I) ^ 2 = -1 := by
    rw [← Polynomial.C_pow, Complex.I_sq]; simp
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
    Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_pow] at hadd hmul
  rw [hM, Matrix.charpoly, Matrix.det_succ_row_zero]
  simp [Matrix.charmatrix_apply, Matrix.det_fin_three, Fin.sum_univ_succ, Fin.succAbove]
  generalize Polynomial.C (a : ℂ) = a' at *
  generalize Polynomial.C (b : ℂ) = b' at *
  generalize Polynomial.C (c : ℂ) = c' at *
  generalize Polynomial.C (u : ℂ) = u' at *
  generalize Polynomial.C (v : ℂ) = v' at *
  generalize Polynomial.C Complex.I = i at *
  generalize (Polynomial.X : Polynomial ℂ) = x at *
  linear_combination ((a' ^ 2 + b' ^ 2 + 2 * c' ^ 2) * x ^ 2 +
      (a' * b' - c' ^ 2) ^ 2 * (i ^ 2 - 1)) * hI +
    x ^ 2 * (u' + v' + a' + b') * hadd - (2 * x ^ 2 + u' * v' + a' * b' - c' ^ 2) * hmul

private theorem twoLossNu_add (r δ₁ δ₂ m₁ m₂ : ℝ) :
    twoLossNuMinus r δ₁ δ₂ m₁ m₂ + twoLossNuPlus r δ₁ δ₂ m₁ m₂ =
      outVar r δ₁ m₁ + outVar r δ₂ m₂ := by
  unfold twoLossNuMinus twoLossNuPlus; ring

private theorem twoLossNu_mul (r δ₁ δ₂ m₁ m₂ : ℝ) :
    twoLossNuMinus r δ₁ δ₂ m₁ m₂ * twoLossNuPlus r δ₁ δ₂ m₁ m₂ =
      outVar r δ₁ m₁ * outVar r δ₂ m₂ - twoLossCorr r δ₁ δ₂ ^ 2 := by
  have h := Real.sq_sqrt (show 0 ≤ (outVar r δ₁ m₁ - outVar r δ₂ m₂) ^ 2 +
    4 * twoLossCorr r δ₁ δ₂ ^ 2 by positivity)
  unfold twoLossNuMinus twoLossNuPlus
  linear_combination (-1 / 4 : ℝ) * h

/-- **Symplectic spectrum of the partial transpose after loss on both modes.** -/
theorem charpoly_ptTwoLossCov {δ₁ δ₂ : ℝ} (r m₁ m₂ : ℝ) (h1 : δ₁ ≤ 1) (h2 : δ₂ ≤ 1) :
    (Complex.I • (symplecticForm * ptTwoLossCov r δ₁ δ₂ m₁ m₂).map Complex.ofReal).charpoly =
      (Polynomial.X - Polynomial.C (twoLossNuMinus r δ₁ δ₂ m₁ m₂ : ℂ)) *
        (Polynomial.X + Polynomial.C (twoLossNuMinus r δ₁ δ₂ m₁ m₂ : ℂ)) *
        ((Polynomial.X - Polynomial.C (twoLossNuPlus r δ₁ δ₂ m₁ m₂ : ℂ)) *
        (Polynomial.X + Polynomial.C (twoLossNuPlus r δ₁ δ₂ m₁ m₂ : ℂ))) := by
  rw [ptTwoLossCov_eq r m₁ m₂ h1 h2]
  exact charpoly_standard (twoLossNu_add r δ₁ δ₂ m₁ m₂) (twoLossNu_mul r δ₁ δ₂ m₁ m₂)

private theorem twoLossCorr_sq {δ₁ δ₂ : ℝ} (r : ℝ) (h1 : δ₁ ≤ 1) (h2 : δ₂ ≤ 1) :
    twoLossCorr r δ₁ δ₂ ^ 2 = (1 - δ₁) * (1 - δ₂) * (Real.cosh (2 * r) ^ 2 - 1) := by
  rw [twoLossCorr, mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith),
    Real.sinh_sq]

private theorem one_le_outVar {r δ m : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hm : 0 ≤ m) :
    1 ≤ outVar r δ m := by
  have hc := Real.one_le_cosh (2 * r)
  unfold outVar
  nlinarith [mul_nonneg h0 hm, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hc)]

private theorem twoLossNuMinus_pos {r δ₁ δ₂ m₁ m₂ : ℝ} (h0 : 0 ≤ δ₁) (h1 : δ₁ ≤ 1) (h0' : 0 ≤ δ₂)
    (h1' : δ₂ ≤ 1) (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) : 0 < twoLossNuMinus r δ₁ δ₂ m₁ m₂ := by
  have hc := Real.one_le_cosh (2 * r)
  have hA := one_le_outVar (r := r) h0 h1 hm₁
  have hB := one_le_outVar (r := r) h0' h1' hm₂
  have hp : 0 < twoLossNuPlus r δ₁ δ₂ m₁ m₂ := by unfold twoLossNuPlus; positivity
  refine pos_of_mul_pos_left ?_ hp.le
  rw [twoLossNu_mul, twoLossCorr_sq r h1 h1']
  have h3 : outVar r δ₁ m₁ = (1 - δ₁) * Real.cosh (2 * r) + δ₁ + 2 * (δ₁ * m₁) := by
    unfold outVar; ring
  have h4 : outVar r δ₂ m₂ = (1 - δ₂) * Real.cosh (2 * r) + δ₂ + 2 * (δ₂ * m₂) := by
    unfold outVar; ring
  have h5 := mul_nonneg h0 hm₁
  have h6 := mul_nonneg h0' hm₂
  have h7 := sub_nonneg.mpr h1
  have h8 := sub_nonneg.mpr h1'
  have h9 : (1 - δ₁) * (1 - δ₂) + δ₁ * (1 - δ₂) + δ₂ * (1 - δ₁) + δ₁ * δ₂ = 1 := by ring
  have h10 : 0 ≤ (Real.cosh (2 * r) - 1) * (δ₁ * (1 - δ₂) + δ₂ * (1 - δ₁)) :=
    mul_nonneg (by linarith) (by positivity)
  have h11 : 0 ≤ 2 * (δ₁ * m₁) * outVar r δ₂ m₂ := by positivity
  have h12 : 0 ≤ ((1 - δ₁) * Real.cosh (2 * r) + δ₁) * (2 * (δ₂ * m₂)) := by positivity
  rw [h4] at h11
  rw [h3, h4]
  linarith

/-- Logarithmic negativity `max (0, -log₂ ν₋)` of the covariance matrix after loss on both modes. -/
def twoLossLogNeg (r δ₁ δ₂ m₁ m₂ : ℝ) : ℝ :=
  max 0 (-Real.logb 2 (twoLossNuMinus r δ₁ δ₂ m₁ m₂))

/-- With no loss on mode 2 the formula is the one for loss on one mode. -/
theorem twoLossLogNeg_zero_right (r δ m₁ m₂ : ℝ) :
    twoLossLogNeg r δ 0 m₁ m₂ = lossyLogNeg r δ m₁ := by
  have h : outVar r 0 m₂ = Real.cosh (2 * r) := by unfold outVar; ring
  simp [twoLossLogNeg, lossyLogNeg, twoLossNuMinus, nuMinus, h, twoLossCorr, pairCorr]

/-- **Exact threshold for loss on both modes into warm environments**, for the covariance matrix. In
contrast to loss on one mode, the squeezing `r` enters, unless one of `δ₁ m₁`, `δ₂ m₂` vanishes or
the bracket on the right is at most zero. -/
theorem twoLossLogNeg_pos_iff {r δ₁ δ₂ m₁ m₂ : ℝ} (h0 : 0 ≤ δ₁) (h1 : δ₁ ≤ 1) (h0' : 0 ≤ δ₂)
    (h1' : δ₂ ≤ 1) (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) :
    0 < twoLossLogNeg r δ₁ δ₂ m₁ m₂ ↔
      2 * (δ₁ * m₁) * (δ₂ * m₂) < (Real.cosh (2 * r) - 1) *
        ((1 - δ₁) * (1 - δ₂) - (1 - δ₁) * (δ₂ * m₂) - (1 - δ₂) * (δ₁ * m₁)) := by
  have hν := twoLossNuMinus_pos (r := r) h0 h1 h0' h1' hm₁ hm₂
  have hA := one_le_outVar (r := r) h0 h1 hm₁
  have hB := one_le_outVar (r := r) h0' h1' hm₂
  have hadd := twoLossNu_add r δ₁ δ₂ m₁ m₂
  have hmul := twoLossNu_mul r δ₁ δ₂ m₁ m₂
  have hle : twoLossNuMinus r δ₁ δ₂ m₁ m₂ ≤ twoLossNuPlus r δ₁ δ₂ m₁ m₂ := by
    have := Real.sqrt_nonneg ((outVar r δ₁ m₁ - outVar r δ₂ m₂) ^ 2 +
      4 * twoLossCorr r δ₁ δ₂ ^ 2)
    unfold twoLossNuMinus twoLossNuPlus; linarith
  have hf : (1 - twoLossNuMinus r δ₁ δ₂ m₁ m₂) * (1 - twoLossNuPlus r δ₁ δ₂ m₁ m₂) =
      2 * (2 * (δ₁ * m₁) * (δ₂ * m₂) - (Real.cosh (2 * r) - 1) *
        ((1 - δ₁) * (1 - δ₂) - (1 - δ₁) * (δ₂ * m₂) - (1 - δ₂) * (δ₁ * m₁))) := by
    rw [twoLossCorr_sq r h1 h1'] at hmul
    unfold outVar at hadd hmul
    linear_combination hmul - hadd
  rw [twoLossLogNeg, lt_max_iff]
  simp only [lt_irrefl, false_or, Left.neg_pos_iff]
  rw [Real.logb_neg_iff (by norm_num) hν]
  constructor
  · intro h
    have h2 : 1 < twoLossNuPlus r δ₁ δ₂ m₁ m₂ := by linarith
    nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr h2)]
  · intro h
    by_contra hc
    have hc' := not_lt.mp hc
    nlinarith [mul_nonneg (sub_nonneg.mpr hc') (sub_nonneg.mpr (hc'.trans hle))]

/-- **Loss into the vacuum on both modes never removes the entanglement**: for every nonzero
squeezing and all lost fractions below one the covariance matrix has positive logarithmic
negativity. -/
theorem twoLossLogNeg_vacuum_pos {r δ₁ δ₂ : ℝ} (hr : r ≠ 0) (h0 : 0 ≤ δ₁) (h1 : δ₁ < 1)
    (h0' : 0 ≤ δ₂) (h1' : δ₂ < 1) : 0 < twoLossLogNeg r δ₁ δ₂ 0 0 := by
  rw [twoLossLogNeg_pos_iff h0 h1.le h0' h1'.le le_rfl le_rfl]
  have hc : 1 < Real.cosh (2 * r) := Real.one_lt_cosh.mpr (by simpa using hr)
  have := mul_pos (sub_pos.mpr hc) (mul_pos (sub_pos.mpr h1) (sub_pos.mpr h1'))
  simpa using this

/-! ## Loss on both modes: Hilbert space -/

/-- The truncated, normalised squeezed vacuum after mode 1 has lost the fraction `δ₁` and mode 2
the fraction `δ₂`, both into the vacuum. -/
def twoLossPair (r δ₁ δ₂ : ℝ) (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  krausMap (fun k => (1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ lossKraus δ₂ N k) (lossyPair r δ₁ N)

/-- The pair with loss on both modes is a density operator for every cutoff. -/
theorem twoLossPair_isDensityOperator (r : ℝ) {δ₁ δ₂ : ℝ} (h0 : 0 ≤ δ₁) (h1 : δ₁ ≤ 1)
    (h0' : 0 ≤ δ₂) (h1' : δ₂ ≤ 1) {N : ℕ} (hN : N ≠ 0) :
    IsDensityOperator (twoLossPair r δ₁ δ₂ N) := by
  refine krausMap_isDensityOperator ?_ (lossyPair_isDensityOperator r h0 h1 hN)
  have hK := isKrausChannel_lossKraus h0' h1' N
  unfold IsKrausChannel at hK ⊢
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]
  rw [← Matrix.one_kronecker_one, ← hK]
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]

private theorem one_kron_conj_apply {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ)
    (X : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) (a a' c c' : Fin N) :
    (((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ B) * X *
      ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ B)ᴴ) (a, c) (a', c') =
      ∑ j, ∑ j', B c j * X (a, j) (a', j') * star (B c' j') := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type_right, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, apply_ite star, star_zero, Finset.sum_mul]
  rw [Finset.sum_comm]

private def twoTerm (t δ₁ δ₂ : ℝ) (N a a' c c' k : ℕ) : ℝ :=
  if c + k < N ∧ c' + k < N then
    (√((c + k).choose k) * √(1 - δ₂) ^ c * √δ₂ ^ k) *
      (√((c' + k).choose k) * √(1 - δ₂) ^ c' * √δ₂ ^ k) * lossyElem t δ₁ (a + (c' + k)) a a'
  else 0

private theorem ptB_twoLossPair_apply (r δ₂ : ℝ) {δ₁ : ℝ} (h0 : 0 ≤ δ₁) {N : ℕ}
    (a a' c c' : Fin N) (hs : (a : ℕ) + c' = a' + c) :
    ptB (twoLossPair r δ₁ δ₂ N) (a, c') (a', c) =
      (((∑ n ∈ Finset.range N, (Real.tanh r ^ 2) ^ n)⁻¹ *
        ∑ k ∈ Finset.range N, twoTerm (Real.tanh r) δ₁ δ₂ N a a' c c' k : ℝ) : ℂ) := by
  have hX : ∀ j j' : Fin N, lossyPair r δ₁ N (a, j) (a', j') =
      ptB (lossyPair r δ₁ N) (a, j') (a', j) := fun _ _ => rfl
  rw [ptB, Matrix.of_apply, twoLossPair, krausMap, Matrix.sum_apply]
  simp only [one_kron_conj_apply, hX, ptB_lossyPair_apply r h0]
  rw [Finset.mul_sum, Complex.ofReal_sum, ← Fin.sum_univ_eq_sum_range (fun k =>
    (((∑ n ∈ Finset.range N, (Real.tanh r ^ 2) ^ n)⁻¹ *
      twoTerm (Real.tanh r) δ₁ δ₂ N a a' c c' k : ℝ) : ℂ)) N]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [twoTerm]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨c + k, h.1⟩ : Fin N)]
    · rw [Finset.sum_eq_single (⟨c' + k, h.2⟩ : Fin N)]
      · simp only [lossKraus, Matrix.of_apply]
        rw [ite_eq_left (show (a : ℕ) + (c' + k) = a' + (c + k) by omega)]
        simp only [ite_true, Complex.star_def, Complex.conj_ofReal]
        push_cast; ring
      · intro j _ hj
        rw [lossKraus, Matrix.of_apply, Matrix.of_apply, ite_eq_right (show ¬(j : ℕ) = c' + k from
          fun h' => hj (Fin.ext h')), star_zero, mul_zero]
      · simp
    · intro j _ hj
      refine Finset.sum_eq_zero fun j' _ => ?_
      rw [lossKraus, Matrix.of_apply, Matrix.of_apply, ite_eq_right (show ¬(j : ℕ) = c + k from
        fun h' => hj (Fin.ext h')), zero_mul, zero_mul]
    · simp
  · rw [mul_zero, Complex.ofReal_zero]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ => ?_
    simp only [lossKraus, Matrix.of_apply]
    have hj := j.2
    have hj' := j'.2
    by_cases h1 : (j : ℕ) = c + k
    · rw [ite_eq_right (show ¬(j' : ℕ) = c' + k by omega)]; simp
    · rw [ite_eq_right h1]; simp

private theorem quadForm_nonneg {Y : Matrix (Fin 2) (Fin 2) ℂ} (hY : Y.PosSemidef) (x y : ℝ) :
    0 ≤ x ^ 2 * (Y 0 0).re + x * y * ((Y 0 1).re + (Y 1 0).re) + y ^ 2 * (Y 1 1).re := by
  have h := (Complex.le_def.mp (hY.dotProduct_mulVec_nonneg ![(x : ℂ), (y : ℂ)])).1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
  linarith

private theorem le_traceNorm_of_minor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (ht : A.trace = 1) {f : Fin 2 → ι}
    (hf : Function.Injective f) (x y : ℝ) :
    (x ^ 2 + y ^ 2) * 1 - 2 * (x ^ 2 * (A (f 0) (f 0)).re +
      x * y * ((A (f 0) (f 1)).re + (A (f 1) (f 0)).re) + y ^ 2 * (A (f 1) (f 1)).re) ≤
      (x ^ 2 + y ^ 2) * traceNorm A := by
  have hs := self_eq_posPart_sub_negPart hA
  have hsre : ∀ i j, (A i j).re = (posPart hA i j).re - (negPart hA i j).re := fun i j => by
    rw [← Complex.sub_re, ← Matrix.sub_apply, ← hs]
  have h1 := traceNorm_hermitian_eq_pos_add_neg hA
  have h2 : (1 : ℝ) = (posPart hA).trace.re - (negPart hA).trace.re := by
    rw [← Complex.sub_re, ← Matrix.trace_sub, ← hs, ht, Complex.one_re]
  have hp := quadForm_nonneg ((posPart_posSemidef hA).submatrix f) x y
  have hn := quadForm_nonneg ((negPart_posSemidef hA).submatrix f) (-y) x
  simp only [Matrix.submatrix_apply] at hp hn
  have htr : (negPart hA (f 0) (f 0)).re + (negPart hA (f 1) (f 1)).re ≤
      (negPart hA).trace.re := by
    have h := sum_comp_injective_le hf (D := fun i => (negPart hA i i).re)
      fun i => (Complex.le_def.mp (negPart_posSemidef hA).diag_nonneg).1
    rw [Fin.sum_univ_two] at h
    rw [Matrix.trace, Complex.re_sum]
    exact h
  have h3 := mul_le_mul_of_nonneg_left htr (show 0 ≤ x ^ 2 + y ^ 2 by positivity)
  rw [hsre, hsre, hsre, hsre, h1, h2]
  nlinarith

private theorem exists_neg_direction {α β x : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : α * β < x ^ 2) :
    ∃ u v : ℝ, 0 < u ^ 2 + v ^ 2 ∧ u ^ 2 * α + u * v * (x + x) + v ^ 2 * β < 0 := by
  have hβ1 : 0 < β + 1 := by linarith
  have hΔ : 0 < x ^ 2 - α * β := by linarith
  have hx : 0 < x ^ 2 := by nlinarith [mul_nonneg hα hβ]
  refine ⟨x, -(α + (x ^ 2 - α * β) / (β + 1)), by positivity, ?_⟩
  have hη : 0 < (x ^ 2 - α * β) / (β + 1) := div_pos hΔ hβ1
  have hη' : (x ^ 2 - α * β) / (β + 1) * (β + 1) = x ^ 2 - α * β := div_mul_cancel₀ _ hβ1.ne'
  generalize (x ^ 2 - α * β) / (β + 1) = η at hη hη'
  have h1 : x ^ 2 * α + x * -(α + η) * (x + x) + (-(α + η)) ^ 2 * β =
      -(α * (x ^ 2 - α * β)) - η * (η * (β + 2)) := by
    linear_combination (2 * η) * hη'
  rw [h1]
  have := mul_pos hη (mul_pos hη (show 0 < β + 2 by linarith))
  nlinarith [mul_nonneg hα hΔ.le]

private theorem sum_twoTerm (t : ℝ) {δ₁ δ₂ : ℝ} (h0' : 0 ≤ δ₂) (h1 : δ₁ ≤ 1) (h1' : δ₂ ≤ 1)
    (n : ℕ) :
    (∑ k ∈ Finset.range (n + 2), twoTerm t δ₁ δ₂ (n + 2) 0 0 1 1 k =
      (∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) * (t ^ 2 * δ₁ * δ₂) ^ k) *
        (t ^ 2 * (δ₁ * (1 - δ₂)))) ∧
    (∑ k ∈ Finset.range (n + 2), twoTerm t δ₁ δ₂ (n + 2) 1 1 0 0 k =
      (∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) * (t ^ 2 * δ₁ * δ₂) ^ k) *
        (t ^ 2 * (δ₂ * (1 - δ₁)))) ∧
    (∑ k ∈ Finset.range (n + 2), twoTerm t δ₁ δ₂ (n + 2) 0 1 0 1 k =
      (∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) * (t ^ 2 * δ₁ * δ₂) ^ k) *
        (t * (√(1 - δ₁) * √(1 - δ₂)))) ∧
    (∑ k ∈ Finset.range (n + 2), twoTerm t δ₁ δ₂ (n + 2) 1 0 1 0 k =
      (∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) * (t ^ 2 * δ₁ * δ₂) ^ k) *
        (t * (√(1 - δ₁) * √(1 - δ₂)))) := by
  have hd : ∀ k : ℕ, √δ₂ ^ k * √δ₂ ^ k = δ₂ ^ k := fun k => by
    rw [← mul_pow, Real.mul_self_sqrt h0']
  have hq1 : √(1 - δ₁) * √(1 - δ₁) = 1 - δ₁ := Real.mul_self_sqrt (by linarith)
  have hq2 : √(1 - δ₂) * √(1 - δ₂) = 1 - δ₂ := Real.mul_self_sqrt (by linarith)
  have hk : ∀ k : ℕ, √((k : ℝ) + 1) * √((k : ℝ) + 1) = k + 1 := fun k =>
    Real.mul_self_sqrt (by positivity)
  have hch : ∀ k : ℕ, (1 + k).choose k = k + 1 := fun k => by
    rw [add_comm]; exact Nat.choose_succ_self_right k
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.sum_range_succ, twoTerm, ite_eq_right (by omega), add_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk' => ?_
    have := Finset.mem_range.mp hk'
    rw [twoTerm, ite_eq_left (by omega), lossyElem, ite_eq_left (by omega), hch]
    simp only [zero_add, Nat.sub_zero, Nat.choose_zero_right, pow_zero, pow_one, mul_one,
      Nat.cast_one, Real.sqrt_one]
    push_cast
    calc _ = (√((k : ℝ) + 1) * √((k : ℝ) + 1)) * (√(1 - δ₂) * √(1 - δ₂)) * (√δ₂ ^ k * √δ₂ ^ k) *
          (t ^ (1 + k) * t ^ (1 + k) * δ₁ ^ (1 + k)) := by ring
      _ = _ := by rw [hk, hq2, hd]; ring
  · rw [Finset.sum_range_succ', twoTerm, ite_eq_left (by omega), lossyElem,
      ite_eq_right (by omega), mul_zero, add_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk' => ?_
    have := Finset.mem_range.mp hk'
    rw [twoTerm, ite_eq_left (by omega), lossyElem, ite_eq_left (by omega),
      show 1 + (0 + (k + 1)) - 1 = k + 1 by omega, show 1 + (0 + (k + 1)) - (1 + 1) = k by omega]
    simp only [zero_add, Nat.choose_self, Nat.choose_one_right, pow_zero, mul_one,
      Nat.cast_one, Real.sqrt_one, one_mul]
    push_cast
    rw [Real.sqrt_mul_self (by positivity)]
    calc _ = (√(1 - δ₁) * √(1 - δ₁)) * (√δ₂ ^ (k + 1) * √δ₂ ^ (k + 1)) *
          (t ^ (k + 1) * t ^ (k + 1) * ((k : ℝ) + 1) * δ₁ ^ k) := by ring
      _ = _ := by rw [hq1, hd]; ring
  · rw [Finset.sum_range_succ, twoTerm, ite_eq_right (by omega), add_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk' => ?_
    have := Finset.mem_range.mp hk'
    rw [twoTerm, ite_eq_left (by omega), lossyElem, ite_eq_left (by omega), hch,
      show 0 + (1 + k) - 0 = k + 1 by omega, show 0 + (1 + k) - 1 = k by omega]
    simp only [zero_add, Nat.choose_self, Nat.choose_one_right, Nat.choose_zero_right, pow_zero,
      pow_one, mul_one, Nat.cast_one, Real.sqrt_one, one_mul]
    push_cast
    calc _ = (√((k : ℝ) + 1) * √((k : ℝ) + 1)) * (√δ₂ ^ k * √δ₂ ^ k) *
          (t ^ (k + 1) * t ^ k * δ₁ ^ k * (√(1 - δ₁) * √(1 - δ₂))) := by ring
      _ = _ := by rw [hk, hd]; ring
  · rw [Finset.sum_range_succ, twoTerm, ite_eq_right (by omega), add_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk' => ?_
    have := Finset.mem_range.mp hk'
    rw [twoTerm, ite_eq_left (by omega), lossyElem, ite_eq_left (by omega), hch,
      show 1 + (0 + k) - 0 = k + 1 by omega, show 1 + (0 + k) - 1 = k by omega]
    simp only [zero_add, Nat.choose_self, Nat.choose_one_right, Nat.choose_zero_right, pow_zero,
      pow_one, mul_one, Nat.cast_one, Real.sqrt_one, one_mul, add_zero]
    push_cast
    calc _ = (√((k : ℝ) + 1) * √((k : ℝ) + 1)) * (√δ₂ ^ k * √δ₂ ^ k) *
          (t ^ (k + 1) * t ^ k * δ₁ ^ k * (√(1 - δ₁) * √(1 - δ₂))) := by ring
      _ = _ := by rw [hk, hd]; ring

/-- **Loss into the vacuum on both modes never removes the entanglement, in Hilbert space.** For
every nonzero squeezing and all lost fractions below one there is one positive bound below the
logarithmic negativities of all truncated states, so the entanglement does not fade when the Fock
cutoff is removed. The limit itself is not computed here. -/
theorem exists_pos_le_logNegB_twoLossPair {r δ₁ δ₂ : ℝ} (hr : r ≠ 0) (h0 : 0 ≤ δ₁) (h1 : δ₁ < 1)
    (h0' : 0 ≤ δ₂) (h1' : δ₂ < 1) :
    ∃ E : ℝ, 0 < E ∧ ∀ N, 2 ≤ N → E ≤ logNegB (twoLossPair r δ₁ δ₂ N) := by
  have ht0 : Real.tanh r ≠ 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_ne_zero (Real.sinh_ne_zero.mpr hr) (Real.cosh_pos r).ne'
  have ht1 := tanh_sq_lt_one r
  have hq1 : 0 < 1 - δ₁ := sub_pos.mpr h1
  have hq2 : 0 < 1 - δ₂ := sub_pos.mpr h1'
  set t := Real.tanh r with ht
  have ht2 : 0 < t ^ 2 := by positivity
  have hdet : t ^ 2 * (δ₁ * (1 - δ₂)) * (t ^ 2 * (δ₂ * (1 - δ₁))) <
      (t * (√(1 - δ₁) * √(1 - δ₂))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hq1.le, Real.sq_sqrt hq2.le]
    have h3 : δ₁ * δ₂ ≤ 1 := by nlinarith
    have h4 : t ^ 2 * (δ₁ * δ₂) < 1 := by nlinarith [mul_nonneg h0 h0']
    have h5 := mul_pos (mul_pos ht2 (mul_pos hq1 hq2)) (sub_pos.mpr h4)
    nlinarith
  obtain ⟨u, v, huv, hneg⟩ := exists_neg_direction (by positivity) (by positivity) hdet
  set Q := u ^ 2 * (t ^ 2 * (δ₁ * (1 - δ₂))) + u * v * (t * (√(1 - δ₁) * √(1 - δ₂)) +
    t * (√(1 - δ₁) * √(1 - δ₂))) + v ^ 2 * (t ^ 2 * (δ₂ * (1 - δ₁))) with hQ
  have hε : 0 < 2 * ((1 - t ^ 2) * -Q) / (u ^ 2 + v ^ 2) :=
    div_pos (mul_pos two_pos (mul_pos (sub_pos.mpr ht1) (neg_pos.mpr hneg))) huv
  refine ⟨Real.logb 2 (1 + 2 * ((1 - t ^ 2) * -Q) / (u ^ 2 + v ^ 2)),
    Real.logb_pos (by norm_num) (by linarith), fun N hN => ?_⟩
  refine Real.logb_le_logb_of_le (by norm_num) (by linarith) ?_
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hρ := twoLossPair_isDensityOperator r h0 h1.le h0' h1'.le (show n + 2 ≠ 0 by omega)
  have hS : 1 ≤ ∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) * (t ^ 2 * δ₁ * δ₂) ^ k := by
    have h := Finset.single_le_sum (f := fun k : ℕ => ((k : ℝ) + 1) * (t ^ 2 * δ₁ * δ₂) ^ k)
      (fun k _ => by positivity) (Finset.mem_range.mpr (Nat.succ_pos n))
    simpa using h
  have hP0 := normSum_pos t (show n + 2 ≠ 0 by omega)
  have hP : 1 - t ^ 2 ≤ (∑ k ∈ Finset.range (n + 2), (t ^ 2) ^ k)⁻¹ := by
    have h := (hasSum_geometric_of_lt_one (sq_nonneg t) ht1)
    have h2 := sum_le_hasSum (Finset.range (n + 2)) (fun k _ => by positivity) h
    rw [le_inv_comm₀ (sub_pos.mpr ht1) hP0]
    exact h2
  let f : Fin 2 → Fin (n + 2) × Fin (n + 2) := ![(0, 1), (1, 0)]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
  have hb := le_traceNorm_of_minor (ptB_isHermitian hρ.1.1) ((trace_ptB _).trans hρ.2) hf u v
  obtain ⟨e1, e2, e3, e4⟩ := sum_twoTerm t h0' h1.le h1'.le n
  have hv0 : ((0 : Fin (n + 2)) : ℕ) = 0 := rfl
  have hv1 : ((1 : Fin (n + 2)) : ℕ) = 1 := by simp
  have f1 := ptB_twoLossPair_apply r δ₂ h0 (0 : Fin (n + 2)) 0 1 1 (by simp)
  have f2 := ptB_twoLossPair_apply r δ₂ h0 (1 : Fin (n + 2)) 1 0 0 (by simp)
  have f3 := ptB_twoLossPair_apply r δ₂ h0 (0 : Fin (n + 2)) 1 0 1 (by simp)
  have f4 := ptB_twoLossPair_apply r δ₂ h0 (1 : Fin (n + 2)) 0 1 0 (by simp)
  rw [hv0, hv1, ← ht, e1] at f1
  rw [hv0, hv1, ← ht, e2] at f2
  rw [hv0, hv1, ← ht, e3] at f3
  rw [hv0, hv1, ← ht, e4] at f4
  simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, f1, f2, f3, f4,
    Complex.ofReal_re] at hb
  generalize ∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) * (t ^ 2 * δ₁ * δ₂) ^ k = S at hS hb
  generalize (∑ k ∈ Finset.range (n + 2), (t ^ 2) ^ k)⁻¹ = P at hP hb
  have hPS : 1 - t ^ 2 ≤ P * S := by
    have := mul_le_mul hP hS zero_le_one ((sub_pos.mpr ht1).le.trans hP)
    linarith
  have h6 := mul_le_mul_of_nonneg_right hPS (neg_pos.mpr hneg).le
  rw [← le_sub_iff_add_le', div_le_iff₀ huv]
  linarith

end

end SKEFTHawking.LossyPairWarm
