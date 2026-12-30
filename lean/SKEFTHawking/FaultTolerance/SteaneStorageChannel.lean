import SKEFTHawking.FaultTolerance.SteaneKnillLaflamme

/-!
# Steane storage with perfect CSS recovery

The two bits label X and Z modulo phase, so (true, true) is Y. Each site has
one joint law. Sites are iid and the two masks are corrected separately.
Iteration takes fresh independent copies of the preceding block law, as for
disjoint blocks. This is the storage model of #1117, with no gate faults.
The channel-map method is due to Rahn, Doherty and Mabuchi (quant-ph/0111003).
-/

set_option autoImplicit false

namespace SKEFTHawking.FaultTolerance.SteaneStorage

open SteaneDistance

/-- Apply the actual syndrome correction in the phase quotient. -/
def residual (w : Word) : Word :=
  w ^^^ decodeSyndrome (dot 120 w) (dot 102 w) (dot 85 w)

def logicalBit (w : Word) : Bool := dot 127 (residual w)

private theorem cleared : ∀ i : Fin 128, let w := residual (BitVec.ofFin i)
    dot w 120 = false ∧ dot w 102 = false ∧ dot w 85 = false ∧ dot w 0 = false := by
  intro i
  fin_cases i <;> decide

/-- The residual commutes with all six checks. Its commutation signs against
the shipped logical Z and X read out the two logical bits in that order. -/
theorem logical_readout (x z : Word) :
    let r : Label := (residual x, residual z)
    centralizes checks r ∧
    commutes r (encode steaneLogicalZ) = !logicalBit x ∧
    commutes r (encode steaneLogicalX) = !logicalBit z := by
  have clear (v : Word) : dot (residual v) 120 = false ∧ dot (residual v) 102 = false ∧
      dot (residual v) 85 = false ∧ dot (residual v) 0 = false := cleared v.toFin
  obtain ⟨a, b, c, d⟩ := clear x
  obtain ⟨e, f, g, h⟩ := clear z
  have symm (w : Word) : dot w 127 = dot 127 w := by unfold dot; rw [BitVec.and_comm]
  have hx : encode steaneLogicalX = (127, 0) := by decide
  have hz : encode steaneLogicalZ = (0, 127) := by decide
  dsimp only
  rw [check_masks, hx, hz]
  simp only [centralizes, commutes, logicalBit, List.forall_mem_cons, a, b, c, d, e, f, g, h, symm]
  simp

/-- Mask left after removing the all-site representative of the recovered bit. -/
def remainderMask (w : Word) : Word := residual w ^^^ (if logicalBit w then 127 else 0)

private theorem rows (w : Word) :
    let d := remainderMask w
    d = ((if d.getLsbD 3 then 120 else 0) ^^^ (if d.getLsbD 1 then 102 else 0) ^^^
      (if d.getLsbD 0 then 85 else 0)) := by
  have table : ∀ i : Fin 128, let d := remainderMask (BitVec.ofFin i)
      d = ((if d.getLsbD 3 then 120 else 0) ^^^ (if d.getLsbD 1 then 102 else 0) ^^^
        (if d.getLsbD 0 then 85 else 0)) := by
    intro i
    fin_cases i <;> decide
  exact table w.toFin

/-- In the phase quotient the residual differs from the indicated logical
Pauli by a product of the actual generators. Bits 3, 1 and 0 select the rows. -/
theorem residual_quotient (x z : Word) :
    Generated checks (remainderMask x, remainderMask z) := by
  have addX {u v : Word} (hu : Generated checks (u, v)) (r : Word)
      (hr : (r, 0) ∈ checks) (b : Bool) :
      Generated checks (u ^^^ (if b then r else 0), v) := by
    cases b
    · simpa using hu
    · simpa [product] using Generated.step hu hr
  have addZ {u v : Word} (hu : Generated checks (u, v)) (r : Word)
      (hr : (0, r) ∈ checks) (b : Bool) :
      Generated checks (u, v ^^^ (if b then r else 0)) := by
    cases b
    · simpa using hu
    · simpa [product] using Generated.step hu hr
  have a := addX Generated.identity 120 (by rw [check_masks]; decide) ((remainderMask x).getLsbD 3)
  have b := addX a 102 (by rw [check_masks]; decide) ((remainderMask x).getLsbD 1)
  have c := addX b 85 (by rw [check_masks]; decide) ((remainderMask x).getLsbD 0)
  have d := addZ c 120 (by rw [check_masks]; decide) ((remainderMask z).getLsbD 3)
  have e := addZ d 102 (by rw [check_masks]; decide) ((remainderMask z).getLsbD 1)
  have f := addZ e 85 (by rw [check_masks]; decide) ((remainderMask z).getLsbD 0)
  rw [rows x, rows z]
  simpa using f

/-- Number of masks of each weight whose corrected bit is set. -/
theorem failure_histogram : ∀ k : Fin 8,
    (Finset.univ.filter fun i : Fin 128 ↦
      logicalBit (BitVec.ofFin i) ∧ (maskSupport (BitVec.ofFin i)).card = k.val).card =
      ![0, 0, 21, 7, 28, 0, 7, 1] k := by
  intro k
  fin_cases k <;> decide

/-- The seven complements of nonzero dual masks in least-significant-bit site order. -/
def line : Fin 7 → Word := ![7, 25, 42, 97, 82, 76, 52]

def sgn (b : Bool) : ℤ := if b then -1 else 1

def character (m w : Word) : ℤ :=
  ∏ i : Fin 7, sgn (m.getLsb i && w.getLsb i)

/-- A finite character expansion of the decoder, checked in integer arithmetic. -/
theorem decoder_character (w : Word) :
    4 * sgn (logicalBit w) = (∑ j, character (line j) w) - 3 * character 127 w := by
  have table : ∀ i : Fin 128, let v : Word := BitVec.ofFin i
      4 * sgn (logicalBit v) = (∑ j, character (line j) v) - 3 * character 127 v := by
    intro i
    fin_cases i <;> decide
  exact table w.toFin

abbrev Site := Bool × Bool
abbrev Block := Fin 7 → Site
abbrev Law := Site → ℝ

private def pack (v : Fin 7 → Bool) : Word :=
  BitVec.ofBoolListLE [v 0, v 1, v 2, v 3, v 4, v 5, v 6]

private theorem bit_pack (v : Fin 7 → Bool) (i : Fin 7) : (pack v).getLsb i = v i := by
  change (pack v).getLsbD i.val = _
  unfold pack
  rw [BitVec.getLsbD_ofBoolListLE]
  fin_cases i <;> rfl

/-- The pair of logical bits after recovery. -/
def decode (w : Block) : Site :=
  (logicalBit (pack fun i ↦ (w i).1), logicalBit (pack fun i ↦ (w i).2))

noncomputable section

def sign (b : Bool) : ℝ := (sgn b : ℝ)

def chi (m : Word) (v : Fin 7 → Bool) : ℝ :=
  ∏ i : Fin 7, sign (m.getLsb i && v i)

private theorem chi_cast (m : Word) (v : Fin 7 → Bool) :
    (character m (pack v) : ℝ) = chi m v := by
  simp only [character, Int.cast_prod, bit_pack, chi, sign]

private theorem expansion (v : Fin 7 → Bool) :
    4 * sign (logicalBit (pack v)) = (∑ j, chi (line j) v) - 3 * chi 127 v := by
  have h := congrArg (fun n : ℤ ↦ (n : ℝ)) (decoder_character (pack v))
  simpa only [Int.cast_mul, Int.cast_sub, Int.cast_sum, Int.cast_ofNat, chi_cast, sign] using h

/-- Product weights allow arbitrary X/Z dependence within one site. -/
def iid (P : Law) (w : Block) : ℝ := ∏ i, P (w i)

/-- Push the seven-site product through the decoder. -/
def step (P : Law) (u : Site) : ℝ := ∑ w : Block, if decode w = u then iid P w else 0

theorem step_nonneg {P : Law} (hp : ∀ u, 0 ≤ P u) (u : Site) : 0 ≤ step P u := by
  apply Finset.sum_nonneg
  intro w _
  split
  · exact Finset.prod_nonneg fun i _ ↦ hp (w i)
  · exact le_rfl

private theorem push (P : Law) (f : Site → ℝ) :
    ∑ u, step P u * f u = ∑ w, iid P w * f (decode w) := by
  simp only [step, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

theorem step_mass (P : Law) : ∑ u, step P u = (∑ u, P u) ^ 7 := by
  have h := push P (fun _ ↦ 1)
  simp only [mul_one] at h
  rw [h]
  exact (Fintype.sum_pow P 7).symm

/-! ## Character averages under the product law -/

def xBias (P : Law) : ℝ := ∑ u, P u * sign u.1
def zBias (P : Law) : ℝ := ∑ u, P u * sign u.2
def jointBias (P : Law) : ℝ := ∑ u, P u * (sign u.1 * sign u.2)

/-- Inverse transform in I, X, Z, Y coordinates. -/
theorem mass_from_bias (P : Law) (h : ∑ u, P u = 1) (u : Site) :
    P u = (1 + sign u.1 * xBias P + sign u.2 * zBias P +
      sign u.1 * sign u.2 * jointBias P) / 4 := by
  rcases u with ⟨x, z⟩
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at h
  cases x <;> cases z <;>
    norm_num [xBias, zBias, jointBias, Fintype.sum_prod_type, Fintype.sum_bool, sign, sgn] <;>
    linarith

private def X (w : Block) (i : Fin 7) : Bool := (w i).1
private def Z (w : Block) (i : Fin 7) : Bool := (w i).2

private def moment (P : Law) (m n : Word) : ℝ :=
  ∑ w, iid P w * (chi m (X w) * chi n (Z w))

/-- Numbers of shared, X-only and Z-only sites of a pair of characters. -/
private def shape (m n : Word) : ℕ × ℕ × ℕ :=
  let s := Finset.univ.filter fun i : Fin 7 ↦ m.getLsb i
  let t := Finset.univ.filter fun i : Fin 7 ↦ ¬m.getLsb i
  ((s.filter fun i ↦ n.getLsb i).card, (s.filter fun i ↦ ¬n.getLsb i).card,
    (t.filter fun i ↦ n.getLsb i).card)

private theorem factor (P : Law) (h : ∑ u, P u = 1) (m n : Word) :
    moment P m n = jointBias P ^ (shape m n).1 * xBias P ^ (shape m n).2.1 *
      zBias P ^ (shape m n).2.2 := by
  let f (i : Fin 7) (u : Site) :=
    P u * (sign (m.getLsb i && u.1) * sign (n.getLsb i && u.2))
  have single (i : Fin 7) : ∑ u, f i u =
      if m.getLsb i then (if n.getLsb i then jointBias P else xBias P)
      else (if n.getLsb i then zBias P else 1) := by
    have hs : sign false = 1 := by norm_num [sign, sgn]
    unfold f
    cases m.getLsb i <;> cases n.getLsb i <;> simp [hs, h, jointBias, xBias, zBias]
  calc
    moment P m n = ∏ i, ∑ u, f i u := by
      rw [Fintype.prod_sum f]
      simp only [f, Finset.prod_mul_distrib, moment, iid, chi, X, Z]
    _ = _ := by
      simp only [single, Finset.prod_ite, Finset.prod_const, one_pow, mul_one, shape]

private theorem expand_sum (v : Block → Fin 7 → Bool) (b : Block → ℝ) :
    4 * (∑ w, b w * sign (logicalBit (pack (v w)))) =
      (∑ j, ∑ w, b w * chi (line j) (v w)) - 3 * ∑ w, b w * chi 127 (v w) := by
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j w ↦ b w * chi (line j) (v w))]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  rw [← Finset.mul_sum, mul_left_comm, expansion]
  ring

private theorem chi_zero (v : Fin 7 → Bool) : chi 0 v = 1 := by
  simp [chi, sign, sgn]

def F (a : ℝ) : ℝ := (7 * a ^ 3 - 3 * a ^ 7) / 4

theorem xBias_step (P : Law) (h : ∑ u, P u = 1) : xBias (step P) = F (xBias P) := by
  have lines (j : Fin 7) : shape (line j) 0 = (0, 3, 0) := by decide +revert
  have full : shape 127 0 = (0, 7, 0) := by decide
  have mx (m : Word) : (∑ w, iid P w * chi m (X w)) = moment P m 0 := by
    simp only [moment, chi_zero, mul_one]
  unfold xBias
  rw [push P (fun u ↦ sign u.1)]
  change (∑ w, iid P w * sign (logicalBit (pack (X w)))) = F (xBias P)
  have e := expand_sum X (iid P)
  simp only [mx, factor P h, lines, full, pow_zero, one_mul, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at e
  unfold F
  linarith

theorem zBias_step (P : Law) (h : ∑ u, P u = 1) : zBias (step P) = F (zBias P) := by
  have lines (j : Fin 7) : shape 0 (line j) = (0, 0, 3) := by decide +revert
  have full : shape 0 127 = (0, 0, 7) := by decide
  have mz (m : Word) : (∑ w, iid P w * chi m (Z w)) = moment P 0 m := by
    simp only [moment, chi_zero, one_mul]
  unfold zBias
  rw [push P (fun u ↦ sign u.2)]
  change (∑ w, iid P w * sign (logicalBit (pack (Z w)))) = F (zBias P)
  have e := expand_sum Z (iid P)
  simp only [mz, factor P h, lines, full, pow_zero, one_mul, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at e
  unfold F
  linarith

def G (a b c : ℝ) : ℝ :=
  (7 * c ^ 3 + 42 * a ^ 2 * b ^ 2 * c - 21 * (a ^ 4 + b ^ 4) * c ^ 3 + 9 * c ^ 7) / 16

private theorem joint_expansion (P : Law) :
    16 * jointBias (step P) =
      (∑ i, ((∑ j, moment P (line i) (line j)) - 3 * moment P (line i) 127)) -
      3 * ((∑ j, moment P 127 (line j)) - 3 * moment P 127 127) := by
  let row (m : Word) := ∑ w, iid P w * (chi m (X w) * sign (logicalBit (pack (Z w))))
  have hz (m : Word) : 4 * row m =
      (∑ j, moment P m (line j)) - 3 * moment P m 127 := by
    simpa only [row, moment, mul_assoc] using
      expand_sum Z (fun w ↦ iid P w * chi m (X w))
  have hx : 4 * jointBias (step P) = (∑ i, row (line i)) - 3 * row 127 := by
    unfold jointBias
    rw [push P (fun u ↦ sign u.1 * sign u.2)]
    have swap (w : Block) (a : ℝ) :
        sign (logicalBit (pack (Z w))) * a = a * sign (logicalBit (pack (Z w))) :=
      mul_comm _ _
    change 4 * (∑ w, iid P w * (sign (logicalBit (pack (X w))) *
      sign (logicalBit (pack (Z w))))) = _
    simpa only [row, mul_assoc, swap] using
      expand_sum X (fun w ↦ iid P w * sign (logicalBit (pack (Z w))))
  rw [show (16 : ℝ) = 4 * 4 by norm_num, mul_assoc, hx, mul_sub, Finset.mul_sum,
    mul_left_comm (4 : ℝ) 3, hz]
  simp only [hz]

/-- The joint bias retains the correlation of X and Z on a single site. -/
theorem jointBias_step (P : Law) (h : ∑ u, P u = 1) :
    jointBias (step P) = G (xBias P) (zBias P) (jointBias P) := by
  have ll : ∀ i j : Fin 7, shape (line i) (line j) =
      if j = i then (3, 0, 0) else (1, 2, 2) := by decide
  have lf : ∀ i : Fin 7, shape (line i) 127 = (3, 0, 4) := by decide
  have fl : ∀ i : Fin 7, shape 127 (line i) = (3, 4, 0) := by decide
  have ff : shape 127 127 = (7, 0, 0) := by decide
  have pair (i j : Fin 7) : moment P (line i) (line j) =
      jointBias P * xBias P ^ 2 * zBias P ^ 2 +
      (if j = i then jointBias P ^ 3 - jointBias P * xBias P ^ 2 * zBias P ^ 2 else 0) := by
    rw [factor P h, ll]
    split <;> simp
  have e := joint_expansion P
  simp only [pair, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  simp only [factor P h, lf, fl, ff] at e
  simp at e
  unfold G
  linarith

/-- The scalar error probability, grouped by input weight. -/
def failure (p : ℝ) : ℝ :=
  21 * p ^ 2 * (1 - p) ^ 5 + 7 * p ^ 3 * (1 - p) ^ 4 +
    28 * p ^ 4 * (1 - p) ^ 3 + 7 * p ^ 6 * (1 - p) + p ^ 7

theorem failure_eq (p : ℝ) : failure p = (1 - F (1 - 2 * p)) / 2 := by
  unfold failure F
  ring

/-! ## Scalar dynamics -/

theorem bias_drift (x : ℝ) :
    4 * (F x - x) = x * (1 - x ^ 2) * (3 * x ^ 4 + 3 * x ^ 2 - 4) := by
  unfold F
  ring

theorem failure_bracket : failure (3 / 50) < 3 / 50 ∧ 7 / 100 < failure (7 / 100) := by
  norm_num [failure]

open Filter Topology

/-- The interior fixed bias. -/
def critical : ℝ := Real.sqrt ((Real.sqrt 57 - 3) / 6)

theorem critical_spec :
    870807 / 1000000 < critical ∧ critical < 870808 / 1000000 ∧
    3 * critical ^ 4 + 3 * critical ^ 2 = 4 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 57 by norm_num)
  have h₀ := Real.sqrt_nonneg (57 : ℝ)
  have hl : 75498344 / 10000000 < Real.sqrt 57 := by nlinarith
  have hu : Real.sqrt 57 < 75498345 / 10000000 := by nlinarith
  have hs : critical ^ 2 = (Real.sqrt 57 - 3) / 6 := Real.sq_sqrt (by linarith)
  have hc : 0 ≤ critical := Real.sqrt_nonneg _
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  rw [show critical ^ 4 = (critical ^ 2) ^ 2 by ring, hs]
  linarith

private theorem critical_pos : 0 < critical := lt_trans (by norm_num) critical_spec.1
private theorem critical_lt_one : critical < 1 := lt_trans critical_spec.2.1 (by norm_num)

theorem critical_fixed : F critical = critical := by
  have e := bias_drift critical
  rw [critical_spec.2.2, sub_self, mul_zero] at e
  linarith

/-- The sign changes exactly at the interior fixed point for positive bias below one. -/
theorem drift_sign {x : ℝ} (hx : 0 < x) (hu : x < 1) :
    (F x < x ↔ x < critical) ∧ (x < F x ↔ critical < x) := by
  let m := x * (1 - x ^ 2) * (x + critical) * (3 * (x ^ 2 + critical ^ 2 + 1))
  have hc := critical_pos
  have h1 : 0 < 1 - x ^ 2 := by nlinarith
  have hm : 0 < m := by unfold m; positivity
  have e : 4 * (F x - x) = (x - critical) * m := by
    rw [bias_drift, ← critical_spec.2.2]
    unfold m
    ring
  constructor
  · rw [← sub_neg, ← sub_neg (a := x) (b := critical)]
    rw [← neg_pos, ← mul_pos_iff_of_pos_left (show (0 : ℝ) < 4 by norm_num), mul_neg, e,
      ← neg_mul, mul_pos_iff_of_pos_right hm, neg_pos]
  · rw [← sub_pos, ← sub_pos (a := x) (b := critical)]
    rw [← mul_pos_iff_of_pos_left (show (0 : ℝ) < 4 by norm_num), e,
      mul_pos_iff_of_pos_right hm]

private theorem descend (f : ℝ → ℝ) (lo hi : ℝ) (h : lo ≤ hi) (hc : Continuous f)
    (hb : ∀ x, lo ≤ x → x ≤ hi → lo ≤ f x ∧ f x ≤ x)
    (hs : ∀ x, lo < x → x ≤ hi → f x < x) :
    Tendsto (fun n : ℕ ↦ f^[n] hi) atTop (𝓝 lo) := by
  let u (n : ℕ) := f^[n] hi
  have recu (n : ℕ) : u (n + 1) = f (u n) := Function.iterate_succ_apply' f n hi
  have bound (n : ℕ) : lo ≤ u n ∧ u n ≤ hi := by
    induction n with
    | zero => exact ⟨h, le_rfl⟩
    | succ n ih =>
      rw [recu]
      have a := hb _ ih.1 ih.2
      exact ⟨a.1, a.2.trans ih.2⟩
  have anti : Antitone u := antitone_nat_of_succ_le fun n ↦ by
    rw [recu]
    exact (hb _ (bound n).1 (bound n).2).2
  have lim := tendsto_atTop_ciInf anti ⟨lo, by rintro _ ⟨n, rfl⟩; exact (bound n).1⟩
  have fix : f (⨅ n, u n) = ⨅ n, u n :=
    isFixedPt_of_tendsto_iterate (f := f) (x := hi) lim hc.continuousAt
  have eq : (⨅ n, u n) = lo := by
    have l := le_of_tendsto_of_tendsto tendsto_const_nhds lim
      (Eventually.of_forall fun n ↦ (bound n).1)
    have r := le_of_tendsto_of_tendsto lim tendsto_const_nhds
      (Eventually.of_forall fun n ↦ (bound n).2)
    exact le_antisymm (le_of_not_gt fun e ↦ (hs _ e r).ne fix) l
  rw [eq] at lim
  exact lim


/-! ## Critical correlation and the Pauli law -/

private def loss (c : ℝ) : ℝ :=
  9 / 16 * c * (1 - c ^ 2) * (c + critical ^ 2) * (1 + c ^ 2 + (critical ^ 2) ^ 2)

private theorem critical_correlation (c : ℝ) :
    G critical critical c - critical ^ 2 = (c - critical ^ 2) * (1 - loss c) := by
  have key : 42 * critical ^ 4 = 16 + 9 * critical ^ 4 + 9 * critical ^ 8 := by
    linear_combination (-3 * critical ^ 4 + 3 * critical ^ 2 + 4) * critical_spec.2.2
  unfold G loss
  linear_combination (c * (1 - c ^ 2) / 16) * key

private theorem loss_bounds (c : ℝ) (hl : critical ^ 2 ≤ c) (hu : c ≤ critical) :
    0 < loss c ∧ loss c ≤ 27 / 32 := by
  have hc := critical_pos
  have ht := critical_lt_one
  have h : 0 < c := lt_of_lt_of_le (by positivity) hl
  have h1 : 0 < 1 - c ^ 2 := by nlinarith
  have h2 : (critical ^ 2) ^ 2 ≤ c ^ 2 := by gcongr
  unfold loss
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ 9 / 16 * c * (1 - c ^ 2) * (2 * c) * 3 := by gcongr <;> linarith
    _ ≤ 27 / 32 := by nlinarith [sq_nonneg (c ^ 2 - 1 / 2)]

theorem critical_joint_limit :
    Tendsto (fun n : ℕ ↦ (G critical critical)^[n] critical) atTop (𝓝 (critical ^ 2)) := by
  have hc := critical_pos
  have ht := critical_lt_one
  apply descend _ _ _ (by nlinarith) (by unfold G; fun_prop)
  · intro c hl hu
    obtain ⟨hp, hm⟩ := loss_bounds c hl hu
    constructor
    · rw [← sub_nonneg, critical_correlation]
      exact mul_nonneg (sub_nonneg.mpr hl) (by linarith)
    · nlinarith [critical_correlation c, mul_nonneg (sub_nonneg.mpr hl) hp.le]
  · intro c hl hu
    have hp := (loss_bounds c hl.le hu).1
    nlinarith [critical_correlation c, mul_pos (sub_pos.mpr hl) hp]


/-- Total nonidentity mass q, equally divided among X, Z and Y. -/
def depolarizing (q : ℝ) (u : Site) : ℝ :=
  if u = (false, false) then 1 - q else q / 3

theorem depolarizing_law {q : ℝ} (hl : 0 ≤ q) (hu : q ≤ 1) :
    (∀ u, 0 ≤ depolarizing q u) ∧ ∑ u, depolarizing q u = 1 := by
  constructor
  · intro u
    unfold depolarizing
    split <;> linarith
  · norm_num [Fintype.sum_prod_type, Fintype.sum_bool, depolarizing]
    ring

theorem depolarizing_bias (q : ℝ) :
    xBias (depolarizing q) = 1 - 4 * q / 3 ∧ zBias (depolarizing q) = 1 - 4 * q / 3 ∧
      jointBias (depolarizing q) = 1 - 4 * q / 3 := by
  norm_num [xBias, zBias, jointBias, Fintype.sum_prod_type, Fintype.sum_bool,
    sign, sgn, depolarizing]
  ring

theorem iterate_mass (P : Law) (h : ∑ u, P u = 1) (n : ℕ) :
    ∑ u, step^[n] P u = 1 := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply', step_mass, ih, one_pow]

theorem iterate_bias (P : Law) (h : ∑ u, P u = 1) (n : ℕ) :
    xBias (step^[n] P) = F^[n] (xBias P) ∧ zBias (step^[n] P) = F^[n] (zBias P) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    simp only [Function.iterate_succ_apply', xBias_step _ (iterate_mass P h n),
      zBias_step _ (iterate_mass P h n), ih.1, ih.2, and_self]

def criticalRate : ℝ := 3 * (1 - critical) / 4

theorem critical_rate_bracket :
    96894 / 1000000 < criticalRate ∧ criticalRate < 96895 / 1000000 := by
  unfold criticalRate
  constructor <;> linarith [critical_spec.1, critical_spec.2.1]

private theorem critical_mass : ∑ u, depolarizing criticalRate u = 1 :=
  (depolarizing_law (by linarith [critical_rate_bracket.1])
    (by linarith [critical_rate_bracket.2])).2

private theorem critical_iterates (n : ℕ) :
    let P := step^[n] (depolarizing criticalRate)
    xBias P = critical ∧ zBias P = critical ∧
      jointBias P = (G critical critical)^[n] critical := by
  induction n with
  | zero =>
    have e := depolarizing_bias criticalRate
    rw [show 1 - 4 * criticalRate / 3 = critical by unfold criticalRate; ring] at e
    exact e
  | succ n ih =>
    have h := iterate_mass _ critical_mass n
    obtain ⟨a, b, c⟩ := ih
    simp only [Function.iterate_succ_apply', xBias_step _ h, zBias_step _ h,
      jointBias_step _ h, a, b, c, critical_fixed, and_self]

/-- Starting at critical depolarizing noise, the limiting X and Z bits are independent.
The limit is specific to this starting correlation. -/
theorem critical_pauli_limit (u : Site) :
    Tendsto (fun n : ℕ ↦ step^[n] (depolarizing criticalRate) u) atTop
      (𝓝 (((1 + sign u.1 * critical) / 2) * ((1 + sign u.2 * critical) / 2))) := by
  let f (c : ℝ) := (1 + sign u.1 * critical + sign u.2 * critical + sign u.1 * sign u.2 * c) / 4
  have hc : Continuous f := by unfold f; fun_prop
  have ht := (hc.tendsto _).comp critical_joint_limit
  rw [show (1 + sign u.1 * critical) / 2 * ((1 + sign u.2 * critical) / 2) =
    f (critical ^ 2) by unfold f; ring]
  refine ht.congr' (Eventually.of_forall ?_)
  intro n
  obtain ⟨a, b, c⟩ := critical_iterates n
  dsimp only [Function.comp_apply]
  rw [mass_from_bias _ (iterate_mass _ critical_mass n) u, a, b, c]

theorem critical_failure_limit :
    Tendsto (fun n : ℕ ↦ 1 - step^[n] (depolarizing criticalRate) (false, false)) atTop
      (𝓝 ((3 - 2 * critical - critical ^ 2) / 4)) := by
  have e := (tendsto_const_nhds (x := (1 : ℝ))).sub (critical_pauli_limit (false, false))
  norm_num [sign, sgn] at e
  convert e using 2
  ring


/-! ## Off-critical limits -/

private theorem F_nonneg {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1) : 0 ≤ F x := by
  have h4 : x ^ 4 ≤ 1 := pow_le_one₀ hl hu
  rw [show F x = x ^ 3 * (7 - 3 * x ^ 4) / 4 by unfold F; ring]
  have : 0 ≤ 7 - 3 * x ^ 4 := by linarith
  positivity

private theorem F_le_one {x : ℝ} (hl : 0 ≤ x) : F x ≤ 1 := by
  rw [← sub_nonneg, show 1 - F x = (1 - x) ^ 2 *
    (4 + 8 * x + 12 * x ^ 2 + 9 * x ^ 3 + 6 * x ^ 4 + 3 * x ^ 5) / 4 by unfold F; ring]
  positivity

theorem bias_to_zero {x : ℝ} (hl : 0 ≤ x) (hu : x < critical) :
    Tendsto (fun n : ℕ ↦ F^[n] x) atTop (𝓝 0) := by
  have hd (y : ℝ) (h : 0 < y) (h' : y ≤ x) : F y < y :=
    (drift_sign h (h'.trans_lt (hu.trans critical_lt_one))).1.mpr (h'.trans_lt hu)
  refine descend F 0 x hl (by unfold F; fun_prop) ?_ hd
  intro y h h'
  refine ⟨F_nonneg h (h'.trans (hu.trans critical_lt_one).le), ?_⟩
  rcases h.eq_or_lt with e | e
  · subst y; norm_num [F]
  · exact (hd y e h').le

theorem bias_to_one {x : ℝ} (hl : critical < x) (hu : x ≤ 1) :
    Tendsto (fun n : ℕ ↦ F^[n] x) atTop (𝓝 1) := by
  let f (y : ℝ) := 1 - F (1 - y)
  have hd (y : ℝ) (h : 0 < y) (h' : y ≤ 1 - x) : f y < y := by
    have ht : critical < 1 - y := by linarith
    have e := (drift_sign (critical_pos.trans ht) (by linarith)).2.mpr ht
    unfold f
    linarith
  have hb (y : ℝ) (h : 0 ≤ y) (h' : y ≤ 1 - x) : 0 ≤ f y ∧ f y ≤ y := by
    refine ⟨sub_nonneg.mpr (F_le_one (by linarith [critical_pos])), ?_⟩
    rcases h.eq_or_lt with e | e
    · subst y; norm_num [f, F]
    · exact (hd y e h').le
  have ht := descend f 0 (1 - x) (by linarith) (by unfold f F; fun_prop) hb hd
  have eq (n : ℕ) : f^[n] (1 - x) = 1 - F^[n] x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp [f]
  simpa only [eq, sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub ht

theorem iterate_law {P : Law} (hp : ∀ u, 0 ≤ P u) (n : ℕ) :
    ∀ u, 0 ≤ step^[n] P u := by
  induction n with
  | zero => exact hp
  | succ n ih => rw [Function.iterate_succ_apply']; exact step_nonneg ih

/-- Vanishing storage failure below the depolarizing critical rate. -/
theorem below_threshold {q : ℝ} (hl : 0 ≤ q) (hu : q < criticalRate) :
    Tendsto (fun n : ℕ ↦ 1 - step^[n] (depolarizing q) (false, false)) atTop (𝓝 0) := by
  obtain ⟨hp, h⟩ := depolarizing_law hl (by linarith [critical_rate_bracket.2])
  have ht := bias_to_one (x := 1 - 4 * q / 3) (by unfold criticalRate at hu; linarith)
    (by linarith)
  have hb (n : ℕ) : 0 ≤ 1 - step^[n] (depolarizing q) (false, false) ∧
      1 - step^[n] (depolarizing q) (false, false) ≤ 1 - F^[n] (1 - 4 * q / 3) := by
    obtain ⟨hx, hz⟩ := iterate_bias _ h n
    rw [(depolarizing_bias q).1] at hx
    rw [(depolarizing_bias q).2.1] at hz
    have hm := iterate_mass _ h n
    have hn := iterate_law hp n
    norm_num [xBias, zBias, Fintype.sum_prod_type, Fintype.sum_bool, sign, sgn] at hx hz hm
    constructor <;> linarith [hn (true, true), hn (true, false), hn (false, true)]
  have lim := (tendsto_const_nhds (x := (1 : ℝ))).sub ht
  rw [sub_self] at lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun n ↦ (hb n).1) (fun n ↦ (hb n).2)


private theorem abs_F {x : ℝ} (hx : |x| ≤ 1) : |F x| = F |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx ⊢
    exact abs_of_nonneg (F_nonneg h hx)
  · rw [abs_of_nonpos h] at hx ⊢
    rw [show F x = -F (-x) by unfold F; ring, abs_neg]
    exact abs_of_nonneg (F_nonneg (neg_nonneg.mpr h) hx)

private theorem G_nonneg (x c : ℝ) (hl : 0 ≤ c) (hu : c ≤ 1) : 0 ≤ G x x c := by
  rw [show G x x c = (7 * c ^ 3 + 42 * x ^ 4 * c * (1 - c ^ 2) + 9 * c ^ 7) / 16 by
    unfold G; ring]
  have : 0 ≤ 1 - c ^ 2 := by nlinarith
  positivity

private theorem abs_G (x c : ℝ) (hu : |c| ≤ 1) : |G x x c| = G |x| |x| |c| := by
  have hx (y : ℝ) : G |x| |x| y = G x x y := by
    unfold G
    rw [sq_abs, show |x| ^ 4 = x ^ 4 by simpa using Even.pow_abs (by decide : Even 4) x]
  rw [hx]
  rcases le_total 0 c with h | h
  · rw [abs_of_nonneg h] at hu ⊢
    exact abs_of_nonneg (G_nonneg x c h hu)
  · rw [abs_of_nonpos h] at hu ⊢
    rw [show G x x c = -G x x (-c) by unfold G; ring, abs_neg]
    exact abs_of_nonneg (G_nonneg x _ (neg_nonneg.mpr h) hu)

-- Keep the joint bias strictly inside the unit interval, including at q = 1.
private theorem G_lt_one {x c : ℝ} (hx : 0 ≤ x) (ht : x ≤ critical)
    (hl : 0 ≤ c) (hu : c < 1) : G x x c < 1 := by
  have hh : 42 * x ^ 4 ≤ 25 := by
    have h4 : x ^ 4 ≤ (870808 / 1000000 : ℝ) ^ 4 := by gcongr; exact ht.trans critical_spec.2.1.le
    linarith
  have hd : 0 ≤ (25 - 42 * x ^ 4) * c * (1 + c) := by
    have : 0 ≤ 25 - 42 * x ^ 4 := by linarith
    positivity
  have he : 16 * (1 - G x x c) = (1 - c) *
      (7 + 9 * (1 - c) ^ 2 * (1 + c) + 9 * c ^ 4 * (1 + c + c ^ 2) +
        (25 - 42 * x ^ 4) * c * (1 + c)) := by unfold G; ring
  have : 0 < 1 - c := by linarith
  have hp : 0 < 16 * (1 - G x x c) := by rw [he]; positivity
  linarith

private theorem G_contract {x c : ℝ} (hx : 42 * x ^ 4 ≤ 8) (hl : 0 ≤ c) (hu : c ≤ 1) :
    G x x c ≤ c * ((1 + c ^ 2) / 2) := by
  have he : 16 * (c * ((1 + c ^ 2) / 2) - G x x c) =
      c * (1 - c ^ 2) * (8 - 42 * x ^ 4 + 9 * c ^ 2 + 9 * c ^ 4) := by unfold G; ring
  have h₁ : 0 ≤ 1 - c ^ 2 := by nlinarith
  have h₂ : 0 ≤ 8 - 42 * x ^ 4 := by linarith
  have hp : 0 ≤ 16 * (c * ((1 + c ^ 2) / 2) - G x x c) := by rw [he]; positivity
  linarith


-- Once the marginal is small, the current joint bound supplies a uniform contraction.
private theorem decay_joint (a c : ℕ → ℝ)
    (ha : Tendsto a atTop (𝓝 0)) (ht : ∀ n, |a n| ≤ critical)
    (h0 : |c 0| < 1) (hs : ∀ n, c (n + 1) = G (a n) (a n) (c n)) :
    Tendsto c atTop (𝓝 0) := by
  have hb (n : ℕ) : |c n| < 1 := by
    induction n with
    | zero => exact h0
    | succ n ih =>
      rw [hs, abs_G _ _ ih.le]
      exact G_lt_one (abs_nonneg _) (ht n) (abs_nonneg _) ih
  have lim := (tendsto_const_nhds (x := (42 : ℝ))).mul (ha.abs.pow 4)
  norm_num at lim
  obtain ⟨N, hN⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (show (0 : ℝ) < 8 by norm_num)))
  let k := (1 + |c N| ^ 2) / 2
  have hk : 0 ≤ k := by unfold k; positivity
  have hk' : k < 1 := by unfold k; nlinarith [hb N, abs_nonneg (c N)]
  have est (n : ℕ) : |c (n + N)| ≤ |c N| * k ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : |c (n + N)| ≤ |c N| :=
        ih.trans (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hk hk'.le))
      rw [Nat.succ_add, hs, abs_G _ _ (hb _).le, pow_succ, ← mul_assoc]
      refine (G_contract (hN (n + N) (Nat.le_add_left _ _)).le (abs_nonneg _) (hb _).le).trans ?_
      unfold k
      gcongr
  have hd := (tendsto_const_nhds (x := |c N|)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hk hk')
  rw [mul_zero] at hd
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply (tendsto_add_atTop_iff_nat N).mp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
    (fun n ↦ abs_nonneg _) est

/-- At every rate strictly above the critical rate, even past zero initial bias,
the four Pauli masses converge to the uniform law. -/
theorem above_threshold {q : ℝ} (hl : criticalRate < q) (hu : q ≤ 1) (u : Site) :
    Tendsto (fun n : ℕ ↦ step^[n] (depolarizing q) u) atTop (𝓝 (1 / 4)) := by
  let P (n : ℕ) := step^[n] (depolarizing q)
  let a (n : ℕ) := F^[n] (1 - 4 * q / 3)
  have h := (depolarizing_law (q := q) (by linarith [critical_rate_bracket.1]) hu).2
  have ha (n : ℕ) : xBias (P n) = a n ∧ zBias (P n) = a n := by
    obtain ⟨hx, hz⟩ := iterate_bias _ h n
    rw [(depolarizing_bias q).1] at hx
    rw [(depolarizing_bias q).2.1] at hz
    exact ⟨hx, hz⟩
  have h0 : |1 - 4 * q / 3| < critical := by
    unfold criticalRate at hl
    rw [abs_lt]
    constructor <;> linarith [critical_spec.1]
  have bound (n : ℕ) : |a n| < critical ∧ |a n| = F^[n] |1 - 4 * q / 3| := by
    induction n with
    | zero => exact ⟨h0, rfl⟩
    | succ n ih =>
      rw [show a (n + 1) = F (a n) from Function.iterate_succ_apply' _ _ _,
        abs_F (ih.1.trans critical_lt_one).le, Function.iterate_succ_apply', ← ih.2]
      refine ⟨?_, rfl⟩
      rcases (abs_nonneg (a n)).eq_or_lt with e | e
      · rw [← e]; simpa [F] using critical_pos
      · exact ((drift_sign e (ih.1.trans critical_lt_one)).1.mpr ih.1).trans ih.1
  have ta : Tendsto a atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    exact (bias_to_zero (abs_nonneg _) h0).congr' (Eventually.of_forall fun n ↦ (bound n).2.symm)
  have tc : Tendsto (fun n ↦ jointBias (P n)) atTop (𝓝 0) := by
    apply decay_joint a _ ta (fun n ↦ (bound n).1.le)
    · change |jointBias (depolarizing q)| < 1
      rw [(depolarizing_bias q).2.2]
      exact h0.trans critical_lt_one
    · intro n
      change jointBias (step^[n + 1] (depolarizing q)) = _
      rw [Function.iterate_succ_apply', jointBias_step _ (iterate_mass _ h n)]
      change G (xBias (P n)) (zBias (P n)) _ = _
      rw [(ha n).1, (ha n).2]
  have lim := (((tendsto_const_nhds (x := (1 : ℝ))).add (ta.const_mul (sign u.1))).add
      (ta.const_mul (sign u.2))).add (tc.const_mul (sign u.1 * sign u.2))
  have res := lim.div_const 4
  simp only [mul_zero, add_zero] at res
  refine res.congr' (Eventually.of_forall ?_)
  intro n
  change _ = P n u
  rw [mass_from_bias (P n) (iterate_mass _ h n), (ha n).1, (ha n).2]


/-! ## Probability coordinates -/

theorem failure_iterate (p : ℝ) (n : ℕ) :
    failure^[n] p = (1 - F^[n] (1 - 2 * p)) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', failure_eq, ih, Function.iterate_succ_apply']
    congr 3
    ring

/-- Exact two-sided scalar threshold on the physical half interval. -/
theorem marginal_limits {p : ℝ} (hl : 0 ≤ p) (hu : p ≤ 1 / 2) :
    (p < (1 - critical) / 2 → Tendsto (fun n : ℕ ↦ failure^[n] p) atTop (𝓝 0)) ∧
    ((1 - critical) / 2 < p → Tendsto (fun n : ℕ ↦ failure^[n] p) atTop (𝓝 (1 / 2))) := by
  simp only [failure_iterate]
  constructor
  · intro h
    have t := bias_to_one (x := 1 - 2 * p) (by linarith) (by linarith)
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub t).div_const 2
  · intro h
    have t := bias_to_zero (x := 1 - 2 * p) (by linarith) (by linarith)
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub t).div_const 2

/-- Criticality is excluded from the correctable interval. -/
theorem depolarizing_threshold {q : ℝ} (hl : 0 ≤ q) (hu : q ≤ 1) :
    Tendsto (fun n : ℕ ↦ 1 - step^[n] (depolarizing q) (false, false)) atTop (𝓝 0) ↔
      q < criticalRate := by
  refine ⟨fun h ↦ ?_, below_threshold hl⟩
  rcases lt_trichotomy q criticalRate with e | e | e
  · exact e
  · subst q
    have h0 := tendsto_nhds_unique h critical_failure_limit
    nlinarith [critical_lt_one, critical_pos]
  · have h0 := tendsto_nhds_unique h
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (above_threshold e hu (false, false)))
    norm_num at h0


theorem scalar_fixed : failure ((1 - critical) / 2) = (1 - critical) / 2 := by
  rw [failure_eq, show 1 - 2 * ((1 - critical) / 2) = critical by ring, critical_fixed]

/-- Actual component error probabilities under the iterated product-block law. -/
theorem component_failure_iterate (P : Law) (h : ∑ u, P u = 1) (n : ℕ) :
    let Q := step^[n] P
    Q (true, false) + Q (true, true) = failure^[n] (P (true, false) + P (true, true)) ∧
    Q (false, true) + Q (true, true) = failure^[n] (P (false, true) + P (true, true)) := by
  have components (R : Law) (hr : ∑ u, R u = 1) :
      1 - 2 * (R (true, false) + R (true, true)) = xBias R ∧
      1 - 2 * (R (false, true) + R (true, true)) = zBias R := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hr
    norm_num [xBias, zBias, Fintype.sum_prod_type, Fintype.sum_bool, sign, sgn]
    constructor <;> linarith
  obtain ⟨hx, hz⟩ := components _ (iterate_mass P h n)
  rw [(iterate_bias P h n).1] at hx
  rw [(iterate_bias P h n).2] at hz
  dsimp only
  rw [failure_iterate, failure_iterate, (components P h).1, (components P h).2]
  constructor <;> linarith

end

end SKEFTHawking.FaultTolerance.SteaneStorage
