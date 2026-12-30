import Mathlib

/-!
# Quartic moment of a complete four-dimensional integer shell

On a shell of even squared radius the coordinate sum is even. Reflection in the hyperplane
normal to (1,1,1,1) therefore permutes the shell. Flipping the first sign before reflection
supplies the other four sign patterns, up to global sign. Averaging the two permutations
gives the spherical quartic moment without a division by the shell size.

This removes a quartic anisotropic component on complete equal-axis shells. It makes no
claim about odd shells, cropped or aliased momenta, radial bias, or higher moments.
-/

namespace SKEFTHawking.EvenShell

/-- Four ordered integer coordinates, including all signs and multiplicities. -/
abbrev Point := ℤ × ℤ × ℤ × ℤ

/-- Squared Euclidean radius. -/
def normSq (x : Point) : ℤ := x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2

/-- Sum of fourth powers of the four coordinates. -/
def quartic (x : Point) : ℤ := x.1 ^ 4 + x.2.1 ^ 4 + x.2.2.1 ^ 4 + x.2.2.2 ^ 4

/-- The box only makes enumeration finite. The membership theorem removes the cutoff. -/
def shell (n : ℤ) : Finset Point :=
  (Finset.Icc (-n, -n, -n, -n) (n, n, n, n)).filter fun x ↦ normSq x = n

@[simp] theorem mem_shell {x : Point} {n : ℤ} : x ∈ shell n ↔ normSq x = n := by
  refine Finset.mem_filter.trans ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rcases x with ⟨a, b, c, d⟩
  simp only [Finset.mem_Icc, Prod.mk_le_mk]
  change a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n at h
  have bound (z : ℤ) (hz : z ^ 2 ≤ n) : -n ≤ z ∧ z ≤ n := by
    constructor
    · linarith [Int.le_self_sq (-z)]
    · exact (Int.le_self_sq z).trans hz
  have ha := bound a (by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d])
  have hb := bound b (by nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg d])
  have hc := bound c (by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d])
  have hd := bound d (by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c])
  exact ⟨⟨ha.1, hb.1, hc.1, hd.1⟩, ha.2, hb.2, hc.2, hd.2⟩

private def flip (x : Point) : Point := (-x.1, x.2)

private theorem norm_flip (x : Point) : normSq (flip x) = normSq x := by
  simp [normSq, flip]

private def total (x : Point) : ℤ := x.1 + x.2.1 + x.2.2.1 + x.2.2.2

private theorem twice_half (x : Point) (hx : Even (normSq x)) :
    2 * (total x / 2) = total x := by
  apply Int.two_mul_ediv_two_of_even
  have diff (z : ℤ) : Even (z ^ 2 - z) := by
    simpa [mul_sub, sq] using Int.even_mul_pred_self z
  have hd : Even (normSq x - total x) := by
    unfold normSq total
    convert (((diff x.1).add (diff x.2.1)).add (diff x.2.2.1)).add (diff x.2.2.2) using 1
    ring
  simpa using hx.sub hd

private def reflect (x : Point) : Point :=
  let t := total x / 2
  (x.1 - t, x.2.1 - t, x.2.2.1 - t, x.2.2.2 - t)

private theorem norm_reflect (x : Point) (hx : Even (normSq x)) :
    normSq (reflect x) = normSq x := by
  have h := twice_half x hx
  unfold reflect normSq
  dsimp only
  unfold total at h ⊢
  linear_combination 2 * ((x.1 + x.2.1 + x.2.2.1 + x.2.2.2) / 2) * h

private theorem reflect_twice (x : Point) (hx : Even (normSq x)) :
    reflect (reflect x) = x := by
  have h := twice_half x hx
  have ht : total (reflect x) / 2 = -(total x / 2) := by
    simp only [reflect, total] at h ⊢
    omega
  unfold reflect at ht
  simp only [reflect, ht, sub_neg_eq_add, sub_add_cancel]

private theorem sum_invariant (n : ℤ) (f : Point → Point)
    (hf : ∀ x ∈ shell n, f x ∈ shell n) (hi : ∀ x ∈ shell n, f (f x) = x)
    (p : Point → ℤ) : ∑ x ∈ shell n, p (f x) = ∑ x ∈ shell n, p x :=
  Finset.sum_nbij' f f hf hf hi hi (fun _ _ ↦ rfl)

-- Doubling the reflected coordinates clears all denominators before expansion.
private def scaled (a b c d : ℤ) : ℤ :=
  (a - b - c - d) ^ 4 + (b - a - c - d) ^ 4 +
    (c - a - b - d) ^ 4 + (d - a - b - c) ^ 4

private theorem scaled_reflect (x : Point) (hx : Even (normSq x)) :
    16 * quartic (reflect x) = scaled x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  rcases x with ⟨a, b, c, d⟩
  have h := twice_half (a, b, c, d) hx
  let t := total (a, b, c, d) / 2
  change 2 * t = a + b + c + d at h
  change 16 * ((a - t) ^ 4 + (b - t) ^ 4 + (c - t) ^ 4 + (d - t) ^ 4) = scaled a b c d
  have dbl (z : ℤ) : 16 * (z - t) ^ 4 = (2 * z - (a + b + c + d)) ^ 4 := by
    rw [← h]
    ring
  simp only [scaled, mul_add, dbl]
  ring

-- Up to global sign, the two sets of four linear forms cover all eight patterns.
private theorem sign_average (a b c d : ℤ) :
    scaled a b c d + scaled (-a) b c d =
      24 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 -
      16 * (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) := by
  unfold scaled
  ring

private theorem pointwise (x : Point) (hx : Even (normSq x)) :
    2 * (quartic (reflect x) + quartic (reflect (flip x)) + quartic x) =
      3 * normSq x ^ 2 := by
  have hf : Even (normSq (flip x)) := by rwa [norm_flip]
  have h := sign_average x.1 x.2.1 x.2.2.1 x.2.2.2
  change scaled x.1 x.2.1 x.2.2.1 x.2.2.2 +
    scaled (flip x).1 (flip x).2.1 (flip x).2.2.1 (flip x).2.2.2 =
    24 * normSq x ^ 2 - 16 * quartic x at h
  rw [← scaled_reflect x hx, ← scaled_reflect (flip x) hf] at h
  linarith only [h]

/-- On every complete even shell, twice the total quartic moment equals the squared
shell index times the number of ordered representations by four squares. Includes zero. -/
theorem even_shell_quartic (n : ℤ) (hn : Even n) :
    2 * ∑ x ∈ shell n, quartic x = n ^ 2 * (shell n).card := by
  have parity (x : Point) (hx : x ∈ shell n) : Even (normSq x) := by
    rwa [mem_shell.mp hx]
  have hr := sum_invariant n reflect
    (fun x hx ↦ mem_shell.mpr ((norm_reflect x (parity x hx)).trans (mem_shell.mp hx)))
    (fun x hx ↦ reflect_twice x (parity x hx)) quartic
  have hf := sum_invariant n flip
    (fun x hx ↦ mem_shell.mpr ((norm_flip x).trans (mem_shell.mp hx)))
    (fun x _ ↦ by simp [flip]) (fun x ↦ quartic (reflect x))
  have h : ∑ x ∈ shell n, 2 * (quartic (reflect x) + quartic (reflect (flip x)) +
      quartic x) = ∑ _x ∈ shell n, 3 * n ^ 2 := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [pointwise x (parity x hx), mem_shell.mp hx]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, hf, hr,
    Finset.sum_const, nsmul_eq_mul] at h
  linarith only [h]

end SKEFTHawking.EvenShell
