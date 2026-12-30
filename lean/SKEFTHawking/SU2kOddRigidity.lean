import SKEFTHawking.SelfDualModularData

/-!
# Odd-level SU(2) modular invariants

This is the odd-level case of the known A-D-E matrix classification (Gannon, math/9902064).
We work with normalized nonnegative integral matrices commuting with the sine matrix and
the diagonal twists. The conclusion concerns matrices only. It does not classify physical
interfaces that give the same matrix.

Write n = k + 2 and U for the alternating Fourier kernel at a primitive 2n-th root.
Since U is a scalar multiple of S with scalar square -2n, commutation gives
U W Uᵀ = -2n W. Each entry is a rational polynomial identity in the root. Transferring
it to a unit power avoids any choice of Galois action on the square-root normalization.
Folding the resulting rows gives signed entries, and applying this to W = 1 proves the
fold is a permutation. Nonnegativity forces equal signs on the support of W. At odd n,
the units n + 2^j then recover the binary digits of each shifted label divided by n.
-/

noncomputable section

open Polynomial Matrix
open scoped Real

namespace SKEFTHawking.SU2kOddRigidity

open SU2kSine

private theorem double_digit (n x : ℕ) (hn : 0 < n) :
    2 * (x / n) ≤ 2 * x / n ∧ 2 * x / n < 2 * (x / n) + 2 := by
  rw [Nat.le_div_iff_mul_le hn, Nat.div_lt_iff_lt_mul hn]
  constructor
  · nlinarith [Nat.div_mul_le_self x n]
  · nlinarith [Nat.lt_mul_div_succ x hn]

/-- The first n quotient parities separate equal-parity labels strictly below n. -/
theorem binary_separation {n a b : ℕ} (ha : a < n) (hb : b < n)
    (hp : a % 2 = b % 2)
    (bits : ∀ j : ℕ, 1 ≤ j → j ≤ n →
      ((n + 2 ^ j) * a / n) % 2 = ((n + 2 ^ j) * b / n) % 2) : a = b := by
  have hn : 0 < n := by omega
  have quot (j : ℕ) (hj : j ≤ n) : 2 ^ j * a / n = 2 ^ j * b / n := by
    induction j with
    | zero => simp [Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb]
    | succ j ih =>
      have h := bits (j + 1) (by omega) hj
      have hq := ih (by omega)
      rw [add_mul, add_mul, add_comm (n * a), add_comm (n * b),
        Nat.add_mul_div_left _ _ hn, Nat.add_mul_div_left _ _ hn,
        pow_succ', mul_assoc, mul_assoc] at h
      rw [pow_succ', mul_assoc, mul_assoc]
      have da := double_digit n (2 ^ j * a) hn
      have db := double_digit n (2 ^ j * b) hn
      omega
  have h := quot n le_rfl
  have sep (x y : ℕ) (he : 2 ^ n * x / n = 2 ^ n * y / n) : x ≤ y := by
    by_contra! hlt
    have hu := Nat.lt_mul_div_succ (2 ^ n * x) hn
    rw [he] at hu
    have hm := Nat.mul_le_mul_left (2 ^ n) (show y + 1 ≤ x by omega)
    nlinarith [Nat.div_mul_le_self (2 ^ n * y) n, Nat.lt_two_pow_self (n := n)]
  exact le_antisymm (sep a b h) (sep b a h.symm)

private theorem binary_unit {n j : ℕ} (hn : Odd n) (hj : 1 ≤ j) :
    (n + 2 ^ j).Coprime (2 * n) := by
  apply Nat.Coprime.mul_right
  · exact Nat.coprime_two_right.mpr (hn.add_even (Even.pow_of_ne_zero (by decide) (by omega)))
  · exact Nat.coprime_self_add_left.mpr ((Nat.coprime_two_left.mpr hn).pow_left j)

/-- Any rational polynomial identity at a primitive m-th root holds at every unit power. -/
theorem transfer {m : ℕ} {z : ℂ} (hm : 0 < m) (hz : IsPrimitiveRoot z m)
    {l : ℕ} (hl : l.Coprime m) (P : ℚ[X]) (h : aeval z P = 0) :
    aeval (z ^ l) P = 0 := by
  have : NeZero m := ⟨hm.ne'⟩
  have hirr := cyclotomic.irreducible_rat hm
  have hd := minpoly.dvd ℚ z h
  rw [← hz.minpoly_eq_cyclotomic_of_irreducible hirr,
    (hz.pow_of_coprime l hl).minpoly_eq_cyclotomic_of_irreducible hirr] at hd
  obtain ⟨Q, rfl⟩ := hd
  rw [map_mul, minpoly.aeval, zero_mul]

/-- The shifted SU(2) labels run from 1 through k+1. -/
abbrev Label (k : ℕ) := Fin (k + 1)

variable {k : ℕ}

/-- Exponential primitive root of order twice the height. -/
def root (k : ℕ) := Complex.exp (2 * Real.pi * Complex.I / (↑(2 * (k + 2) : ℕ) : ℂ))

private theorem primitive (k : ℕ) : IsPrimitiveRoot (root k) (2 * (k + 2)) :=
  Complex.isPrimitiveRoot_exp _ (by omega)

/-- Alternating Fourier kernel. Its normalization relative to S disappears on squaring. -/
def kernel (k : ℕ) (z : ℂ) : Matrix (Label k) (Label k) ℂ :=
  Matrix.of fun i j ↦
    let w := (z ^ (i.val + 1)) ^ (j.val + 1)
    w - w⁻¹

/-- Scalar relating the alternating Fourier kernel and the normalized sine matrix. -/
def scale (k : ℕ) : ℂ := 2 * Complex.I / ↑(√(2 / ((k : ℝ) + 2)))

/-- The square of the normalization is rational and nonzero. -/
theorem scale_sq (k : ℕ) : scale k * scale k = -(↑(2 * (k + 2) : ℕ) : ℂ) := by
  have hs : (↑(√(2 / ((k : ℝ) + 2))) : ℂ) ^ 2 = 2 / ((k : ℂ) + 2) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  unfold scale
  rw [div_mul_div_comm, ← sq, ← sq, hs, mul_pow, Complex.I_sq]
  push_cast
  rw [div_div_eq_mul_div]
  ring

/-- The S-matrix of the packaged modular datum with its label type exposed. -/
abbrev mat (k : ℕ) : Matrix (Label k) (Label k) ℂ := (su2kModular k).S

/-- At the exponential root the kernel is the rescaled S-matrix of the modular datum. -/
theorem kernel_eq (k : ℕ) : kernel k (root k) = scale k • mat k := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  change (root k ^ (i.val + 1)) ^ (j.val + 1) -
    ((root k ^ (i.val + 1)) ^ (j.val + 1))⁻¹ = scale k * ↑(sineS k i j)
  let x : ℝ := (i.val + 1 : ℝ) * (j.val + 1 : ℝ) * π / (k + 2)
  have he : (root k ^ (i.val + 1)) ^ (j.val + 1) = Complex.exp (x * Complex.I) := by
    unfold root x
    rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    have hk : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (show k + 2 ≠ 0 by omega)
    field_simp
  rw [he, ← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, sineS_apply, Complex.ofReal_mul, Complex.ofReal_sin]
  have hs : (↑(√(2 / ((k : ℝ) + 2))) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  unfold scale x
  field_simp
  ring

private def entryPoly (m a b : ℕ) : ℚ[X] :=
  let w := (X ^ a) ^ b
  w - w ^ (m - 1)

private theorem eval_entry {z : ℂ} (hz : IsPrimitiveRoot z (2 * (k + 2)))
    (i j : Label k) :
    aeval z (entryPoly (2 * (k + 2)) (i.val + 1) (j.val + 1)) = kernel k z i j := by
  let w := (z ^ (i.val + 1)) ^ (j.val + 1)
  have h : w ^ (2 * (k + 2)) = 1 := by
    unfold w
    rw [← pow_mul, ← pow_mul, ← mul_assoc, mul_comm _ (2 * (k + 2)), pow_mul,
      hz.pow_eq_one, one_pow]
  have hi : w ^ (2 * (k + 2) - 1) = w⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, Nat.sub_add_cancel (by omega), h]
  simp only [entryPoly, map_sub, map_pow, aeval_X, kernel, of_apply]
  exact congrArg (w - ·) hi

private def liftW (W : Matrix (Label k) (Label k) ℕ) : Matrix (Label k) (Label k) ℂ :=
  W.map Nat.cast

private theorem kernel_conjugation (W : Matrix (Label k) (Label k) ℕ)
    (hc : liftW W * mat k = mat k * liftW W) :
    kernel k (root k) * liftW W * (kernel k (root k))ᵀ =
      (-(↑(2 * (k + 2) : ℕ) : ℂ)) • liftW W := by
  have ho : mat k * (mat k)ᵀ = 1 := (su2kModular k).S_orth
  rw [kernel_eq, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    ← hc, Matrix.mul_assoc, ho, Matrix.mul_one, smul_smul, scale_sq]

private theorem conjugation_power (W : Matrix (Label k) (Label k) ℕ)
    (hc : liftW W * mat k = mat k * liftW W) {l : ℕ} (hl : l.Coprime (2 * (k + 2))) :
    kernel k (root k ^ l) * liftW W * (kernel k (root k ^ l))ᵀ =
      (-(↑(2 * (k + 2) : ℕ) : ℂ)) • liftW W := by
  ext i j
  let m := 2 * (k + 2)
  let P : ℚ[X] := (∑ b : Label k, (∑ a : Label k,
    entryPoly m (i.val + 1) (a.val + 1) * (W a b : ℚ[X])) *
      entryPoly m (j.val + 1) (b.val + 1)) - (-(m : ℚ[X])) * (W i j : ℚ[X])
  have eval (z : ℂ) (hz : IsPrimitiveRoot z (2 * (k + 2))) :
      aeval z P = 0 ↔ (kernel k z * liftW W * (kernel k z)ᵀ) i j =
        ((-(↑(2 * (k + 2) : ℕ) : ℂ)) • liftW W) i j := by
    simp only [P, m, map_sub, map_sum, map_mul, map_neg, map_natCast, eval_entry hz,
      sub_eq_zero, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      smul_eq_mul, liftW, Matrix.map_apply]
  apply (eval _ ((primitive k).pow_of_coprime l hl)).mp
  apply transfer (by omega) (primitive k) hl
  exact (eval _ (primitive k)).mpr (congrArg (fun A ↦ A i j) (kernel_conjugation W hc))

/-- The sign is determined by the parity of the quotient before folding. -/
def sign (l : ℕ) (i : Label k) : ℂ :=
  if (l * (i.val + 1) / (k + 2)) % 2 = 0 then 1 else -1

private theorem row_fold {l : ℕ} (hl : l.Coprime (2 * (k + 2))) (i : Label k) :
    ∃ u : Label k, ∀ j : Label k,
      kernel k (root k ^ l) i j = sign l i * kernel k (root k) u j := by
  let n := k + 2
  let x := l * (i.val + 1)
  let q := x / n
  let r := x % n
  have hn : 0 < n := by unfold n; omega
  have hr : r < n := Nat.mod_lt x hn
  have hr0 : r ≠ 0 := by
    intro h
    have hcop : n.Coprime l := (hl.of_dvd_right (dvd_mul_left _ _)).symm
    have hd : n ∣ i.val + 1 := hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h)
    have := Nat.le_of_dvd (by omega) hd
    unfold n at this
    omega
  have hq : n * q + r = x := Nat.div_add_mod x n
  have unity (t : ℕ) : root k ^ (2 * n * t) = 1 := by
    rw [pow_mul, (primitive k).pow_eq_one, one_pow]
  by_cases he : q % 2 = 0
  · let u : Label k := ⟨r - 1, by unfold n at hr; omega⟩
    have hu : u.val + 1 = r := Nat.sub_add_cancel (by omega)
    have hp : (root k ^ l) ^ (i.val + 1) = root k ^ (u.val + 1) := by
      have eq : q = 2 * (q / 2) := by omega
      rw [← pow_mul, hu]
      change root k ^ x = root k ^ r
      rw [← hq, eq, show n * (2 * (q / 2)) = 2 * n * (q / 2) by ring,
        pow_add, unity, one_mul]
    refine ⟨u, fun j ↦ ?_⟩
    have hs : sign l i = 1 := by unfold sign; exact ite_eq_left he
    simp only [kernel, Matrix.of_apply, hp, hs, one_mul]
  · let u : Label k := ⟨n - r - 1, by unfold n at *; omega⟩
    have hu : u.val + 1 = n - r := Nat.sub_add_cancel (by omega)
    have hp : (root k ^ l) ^ (i.val + 1) = (root k ^ (u.val + 1))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      have eq : q + 1 = 2 * (q / 2 + 1) := by omega
      have hsum : x + (n - r) = 2 * n * (q / 2 + 1) := by
        calc
          _ = n * (q + 1) := by rw [mul_add, mul_one]; omega
          _ = _ := by rw [eq]; ring
      rw [← pow_mul, hu, ← pow_add, hsum, unity]
    refine ⟨u, fun j ↦ ?_⟩
    have hs : sign l i = -1 := by unfold sign; exact ite_eq_right he
    simp only [kernel, Matrix.of_apply, hp, hs, inv_pow, inv_inv]
    ring

private theorem signed_entry (W : Matrix (Label k) (Label k) ℕ)
    (hc : liftW W * mat k = mat k * liftW W) {l : ℕ} (hl : l.Coprime (2 * (k + 2)))
    {i j u v : Label k}
    (hi : ∀ a, kernel k (root k ^ l) i a = sign l i * kernel k (root k) u a)
    (hj : ∀ a, kernel k (root k ^ l) j a = sign l j * kernel k (root k) v a) :
    (W i j : ℂ) = sign l i * sign l j * (W u v : ℂ) := by
  let c := -(↑(2 * (k + 2) : ℕ) : ℂ)
  have hne : c ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  apply mul_left_cancel₀ hne
  rw [mul_left_comm c]
  change (c • liftW W) i j = sign l i * sign l j * (c • liftW W) u v
  conv_lhs => rw [← conjugation_power W hc hl]
  rw [← kernel_conjugation W hc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hi, hj, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- For each unit power, the alternating kernel transforms by a signed permutation of rows. -/
theorem signed_permutation (k l : ℕ) (hl : l.Coprime (2 * (k + 2))) :
    ∃ p : Equiv.Perm (Label k), ∀ i j,
      kernel k (root k ^ l) i j = sign l i * kernel k (root k) (p i) j := by
  choose p hp using row_fold hl
  have one : liftW (1 : Matrix (Label k) (Label k) ℕ) = 1 := by
    ext i j
    simp [liftW, Matrix.one_apply]
  have hc : liftW (1 : Matrix (Label k) (Label k) ℕ) * mat k = mat k * liftW 1 := by
    rw [one, one_mul, mul_one]
  have inj : Function.Injective p := by
    intro i j he
    by_contra hne
    have h := signed_entry 1 hc hl (hp i) (hp j)
    simp [Matrix.one_apply, hne, he, sign] at h
    split_ifs at h <;> norm_num at h
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj), hp⟩

private theorem quotient_parity (W : Matrix (Label k) (Label k) ℕ)
    (hc : liftW W * mat k = mat k * liftW W) {i j : Label k} (hw : W i j ≠ 0)
    {l : ℕ} (hl : l.Coprime (2 * (k + 2))) :
    (l * (i.val + 1) / (k + 2)) % 2 = (l * (j.val + 1) / (k + 2)) % 2 := by
  obtain ⟨p, hp⟩ := signed_permutation k l hl
  have h := signed_entry W hc hl (hp i) (hp j)
  have neg : (W i j : ℂ) ≠ -(W (p i) (p j) : ℂ) := by
    intro he
    have hsum : ((W i j + W (p i) (p j) : ℕ) : ℂ) = 0 := by
      rw [Nat.cast_add, he, neg_add_cancel]
    have : W i j + W (p i) (p j) = 0 := Nat.cast_eq_zero.mp hsum
    omega
  unfold sign at h
  split_ifs at h <;> first | omega | exact (neg (by simpa using h)).elim

private theorem theta_power (k : ℕ) (i : Label k) :
    su2kTheta k i =
      Complex.exp (2 * Real.pi * Complex.I / (↑(4 * (k + 2) : ℕ) : ℂ)) ^
        (i.val * (i.val + 2)) := by
  rw [su2kTheta, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

private theorem twist_parity (i j : Label k) (he : su2kTheta k i = su2kTheta k j) :
    (i.val + 1) % 2 = (j.val + 1) % 2 := by
  let m := 4 * (k + 2)
  let z := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hm : 0 < m := by unfold m; omega
  have hz : IsPrimitiveRoot z m := Complex.isPrimitiveRoot_exp _ hm.ne'
  have red (a : ℕ) : z ^ (a % m) = z ^ a := by
    rw [hz.eq_orderOf]
    exact pow_mod_orderOf z a
  have eq : i.val * (i.val + 2) % m = j.val * (j.val + 2) % m := by
    apply hz.pow_inj (Nat.mod_lt _ hm) (Nat.mod_lt _ hm)
    rw [red, red]
    rwa [theta_power, theta_power] at he
  have htwo : 2 ∣ m := by unfold m; omega
  have h := congrArg (· % 2) eq
  rw [Nat.mod_mod_of_dvd _ htwo, Nat.mod_mod_of_dvd _ htwo] at h
  have bit (a : ℕ) : a * (a + 2) % 2 = a % 2 := by
    rw [Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rw [show (a + 2) % 2 = a % 2 by omega, ha]
  rw [bit, bit] at h
  omega

private theorem diagonal_entry (W : Matrix (Label k) (Label k) ℕ)
    (hc : liftW W * mat k = mat k * liftW W)
    (ht : liftW W * diagonal (su2kTheta k) = diagonal (su2kTheta k) * liftW W)
    (hk : Odd k) (i j : Label k) (hw : W i j ≠ 0) : i = j := by
  have htij := congrArg (fun A : Matrix (Label k) (Label k) ℂ ↦ A i j) ht
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, liftW, Matrix.map_apply] at htij
  have eq : su2kTheta k i = su2kTheta k j := by
    apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr hw : (W i j : ℂ) ≠ 0)
    rw [← htij, mul_comm]
  have hn : Odd (k + 2) := hk.add_even (by decide)
  have h := binary_separation (n := k + 2) (a := i.val + 1) (b := j.val + 1)
    (by omega) (by omega) (twist_parity i j eq)
    (fun _ hj _ ↦ quotient_parity W hc hw (binary_unit hn hj))
  exact Fin.ext (by omega)

private theorem normalized (W : Matrix (Label k) (Label k) ℕ)
    (hc : liftW W * mat k = mat k * liftW W) (h0 : W 0 0 = 1)
    (hd : ∀ i j, W i j ≠ 0 → i = j) : W = 1 := by
  have off (i j : Label k) (h : i ≠ j) : liftW W i j = 0 := by
    have hw : W i j = 0 := by_contra fun hn ↦ h (hd i j hn)
    simp [liftW, hw]
  ext i j
  rw [Matrix.one_apply]
  split_ifs with hij
  · subst j
    have he := congrArg (fun A : Matrix (Label k) (Label k) ℂ ↦ A 0 i) hc
    simp only [Matrix.mul_apply] at he
    rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by rw [off 0 j (Ne.symm hj), zero_mul])
        (by simp),
      Finset.sum_eq_single i (fun j _ hj ↦ by rw [off j i hj, mul_zero]) (by simp)] at he
    have hv : mat k 0 i ≠ 0 := Complex.ofReal_ne_zero.mpr (sineS_vacuum_pos k i).ne'
    have h1 : liftW W 0 0 = 1 := by simp [liftW, h0]
    rw [h1, mul_comm (1 : ℂ)] at he
    have heq : (W i i : ℂ) = 1 := (mul_left_cancel₀ hv he).symm
    exact_mod_cast heq
  · exact by_contra fun h ↦ hij (hd i j h)

/-- The twists of the same datum with their label type exposed. -/
abbrev twists (k : ℕ) : Label k → ℂ := (su2kModular k).θ

/-- At odd level, every normalized nonnegative integral matrix commuting with the
SU(2) S-matrix and the diagonal twists is the identity. -/
theorem odd_level_rigidity (k : ℕ) (hk : Odd k) (W : Matrix (Label k) (Label k) ℕ)
    (h0 : W 0 0 = 1)
    (hS : W.map (Nat.cast : ℕ → ℂ) * mat k =
      mat k * W.map (Nat.cast : ℕ → ℂ))
    (hT : W.map (Nat.cast : ℕ → ℂ) * diagonal (twists k) =
      diagonal (twists k) * W.map (Nat.cast : ℕ → ℂ)) : W = 1 :=
  normalized W hS h0 (diagonal_entry W hS hT hk)

end SKEFTHawking.SU2kOddRigidity
