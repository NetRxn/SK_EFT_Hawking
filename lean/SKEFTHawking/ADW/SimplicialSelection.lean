import SKEFTHawking.ADW.FiniteGrassmannDiracBerezin

/-!
# A source selection rule on finite simplicial patches

Vladimirov and Diakonov, arXiv:1208.1254, equations (18), (19), (22), (26) and (28).
In four dimensions the five zero-curvature words have four bilinear legs and the
three one-curvature words have two. We expand at fixed links. The weights below can
absorb the oriented simplex sign, internal epsilon, couplings, plaquette trace and
normalization. No field-independent curvature term is needed.

Only the finite vertex labels, Dirac matrices and ordered Berezin functional are
reused from the periodic development. No periodic adjacency is used. The rule is
pointwise in arbitrary link matrices, before Haar integration or normalization.
A link-only two-fermion insertion vanishes. This says nothing about a mass gap.
-/

namespace SKEFTHawking.ADW.SimplicialSelection

open FiniteGrassmannCoframe FiniteGrassmannDiracBerezin FiniteGrassmannEvaluation
open scoped Matrix
noncomputable section

variable {L : Torus}

/-- One oriented edge with an internal vector index. The transporter goes from
the tip back to the anchor. False selects e and true selects f. -/
structure Leg (L : Torus) where
  anchor : Site L
  tip : Site L
  axis : Fin 4
  link : Spin4
  hopping : Bool

/-- The endpoint difference and the antisymmetric hop have distinct site support. -/
def frame (a : Leg L) : Grassmann L :=
  let U := dirac a.link
  let G := gamma a.axis
  if a.hopping then
    bilinear L a.anchor a.tip (G * U) - bilinear L a.tip a.anchor (Uᴴ * G)
  else
    Complex.I • (bilinear L a.tip a.tip (Uᴴ * G * U) - bilinear L a.anchor a.anchor G)

theorem frame_grade (a : Leg L) : frame a ∈ grade L 2 := by
  unfold frame
  dsimp only
  split
  · exact Submodule.sub_mem _ (bilinear_grade L _ _ _) (bilinear_grade L _ _ _)
  · exact Submodule.smul_mem _ _
      (Submodule.sub_mem _ (bilinear_grade L _ _ _) (bilinear_grade L _ _ _))

/-- A sum of ordered frame words. No reordering of exterior generators is implicit. -/
def words {ι : Type} [Fintype ι] (c : ι → ℂ) (a : ι → List (Leg L)) : Grassmann L :=
  ∑ i, c i • ((a i).map frame).prod

theorem words_grade {ι : Type} [Fintype ι] (c : ι → ℂ) (a : ι → List (Leg L))
    {m : ℕ} (len : ∀ i, (a i).length = m) : words c a ∈ grade L (2 * m) := by
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  have h := list_product_grade L ((a i).map frame) (by
    intro x hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    exact frame_grade b)
  simpa only [List.length_map, len i] using h

variable {Q E : Grassmann L}

/-- An action power above the remaining degree allowance vanishes. -/
theorem overfull (hq : Q ∈ grade L 4) (he : E ∈ grade L 8)
    (n : ℕ) {d : ℕ} {x : Grassmann L} (hx : x ∈ grade L d)
    (h : 8 * volume L < d + 4 * n) : x * (Q + E) ^ n = 0 := by
  induction n generalizing d x with
  | zero =>
    rw [grade_above_dimension L d (by omega)] at hx
    rw [Submodule.mem_bot] at hx
    rw [hx, zero_mul]
  | succ n ih =>
    rw [pow_succ', ← mul_assoc, mul_add, add_mul]
    rw [ih (SetLike.mul_mem_graded hx hq) (by omega),
      ih (SetLike.mul_mem_graded hx he) (by omega), add_zero]

/-- With eight coordinates per site and minimum action degree four, the Taylor
series terminates after at most twice the number of sites. -/
theorem finite_weight (hq : Q ∈ grade L 4) (he : E ∈ grade L 8)
    (k : ℕ) (hk : 2 * volume L ≤ k) :
    nilExp k (Q + E) = nilExp (2 * volume L) (Q + E) := by
  apply nilExp_cutoff _ _ _ _ hk
  simpa only [one_mul] using overfull hq he (2 * volume L + 1)
    (SetLike.one_mem_graded (grade L)) (by omega)

/-- Every Taylor coefficient, including repeated terms and mixtures of the two
degrees. The insertion may be on arbitrary vertices and need not commute with the action. -/
theorem forbidden_power (hq : Q ∈ grade L 4) (he : E ∈ grade L 8)
    (n : ℕ) {d : ℕ} {x : Grassmann L} (hx : x ∈ grade L d) (hd : d % 4 ≠ 0) :
    berezin L (x * (Q + E) ^ n) = 0 := by
  induction n generalizing d x with
  | zero =>
    rw [pow_zero, mul_one]
    exact berezin_grade_zero L hx (by omega)
  | succ n ih =>
    rw [pow_succ', ← mul_assoc, mul_add, add_mul, map_add]
    rw [ih (SetLike.mul_mem_graded hx hq) (by omega),
      ih (SetLike.mul_mem_graded hx he) (by omega), add_zero]

private theorem graded_power {r : ℕ} {y : Grassmann L} (hy : y ∈ grade L r) (k : ℕ) :
    y ^ k ∈ grade L (r * k) := by
  induction k with
  | zero => rw [Nat.mul_zero, pow_zero]; exact SetLike.one_mem_graded (grade L)
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact SetLike.mul_mem_graded ih hy

/-- Only even powers of a bilinear source can contribute to the
partition function. Odd source coefficients vanish for every cutoff. -/
theorem odd_source_zero (hq : Q ∈ grade L 4) (he : E ∈ grade L 8)
    {B : Grassmann L} (hb : B ∈ grade L 2) {m : ℕ} (hm : Odd m) (cut : ℕ) :
    berezin L (B ^ m * nilExp cut (Q + E)) = 0 := by
  obtain ⟨k, rfl⟩ := hm
  unfold nilExp
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [mul_smul_comm, map_smul, forbidden_power hq he n (graded_power hb _) (by omega),
    smul_zero]

/-- Any link-only matrix, including a path transport or chiral projection, gives
zero at vanishing fermion source. This holds for all orientations and weights. -/
theorem two_point_zero {ι κ : Type} [Fintype ι] [Fintype κ]
    (c : ι → ℂ) (a : ι → List (Leg L)) (ha : ∀ i, (a i).length = 2)
    (b : κ → ℂ) (e : κ → List (Leg L)) (he : ∀ i, (e i).length = 4)
    (x y : Site L) (M : Matrix (Fin 4) (Fin 4) ℂ) (cut : ℕ) :
    berezin L (bilinear L x y M * nilExp cut (words c a + words b e)) = 0 := by
  simpa only [pow_one] using odd_source_zero (words_grade c a ha) (words_grade b e he)
    (bilinear_grade L x y M) (show Odd 1 by decide) cut

/-- Exact saturation for an ordered term with b curvature words and a volume words.
No commutativity of the full exterior algebra is required. -/
theorem saturation {d : ℕ} {x : Grassmann L} (hx : x ∈ grade L d)
    (hq : Q ∈ grade L 4) (he : E ∈ grade L 8) (b a : ℕ)
    (hn : berezin L (x * Q ^ b * E ^ a) ≠ 0) : d + 4 * b + 8 * a = volume L * 8 := by
  by_contra h
  exact hn (berezin_grade_zero L (SetLike.mul_mem_graded
    (SetLike.mul_mem_graded hx (graded_power hq b)) (graded_power he a)) h)

/-- A degree-four probe and its normalization require opposite curvature parity.
The first cannot be supplied solely by eight-fermion words. -/
theorem opposite_parity {x : Grassmann L} (hx : x ∈ grade L 4)
    (hq : Q ∈ grade L 4) (he : E ∈ grade L 8) (b a j k : ℕ)
    (hn : berezin L (x * Q ^ b * E ^ a) ≠ 0) (hz : berezin L (Q ^ j * E ^ k) ≠ 0) :
    b % 2 = 1 ∧ j % 2 = 0 := by
  have hn' := saturation hx hq he b a hn
  have hz' := saturation (SetLike.one_mem_graded (grade L)) hq he j k
    (by simpa only [one_mul] using hz)
  omega

/-- Pairing a homogeneous odd insertion with a degree-preserving reflected
partner always gives zero at zero source, at every link assignment. -/
theorem odd_diagonal_zero (hq : Q ∈ grade L 4) (he : E ∈ grade L 8)
    {d : ℕ} (hd : Odd d) {x y : Grassmann L} (hx : x ∈ grade L d)
    (hy : y ∈ grade L d) (cut : ℕ) :
    berezin L (x * y * nilExp cut (Q + E)) = 0 := by
  obtain ⟨m, rfl⟩ := hd
  unfold nilExp
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [mul_smul_comm, map_smul,
    forbidden_power hq he n (SetLike.mul_mem_graded hx hy) (by omega), smul_zero]

open scoped ComplexOrder in
/-- It suffices to know the homogeneous odd diagonals. Every positive
semidefinite completion is zero, irrespective of the mixed entries. -/
theorem positive_odd_completion_zero {ι Ω : Type} [Fintype ι]
    (q e : Ω → Grassmann L) (hq : ∀ w, q w ∈ grade L 4) (he : ∀ w, e w ∈ grade L 8)
    (d : ι → ℕ) (hd : ∀ i, Odd (d i)) (x y : ι → Ω → Grassmann L)
    (hx : ∀ i w, x i w ∈ grade L (d i)) (hy : ∀ i w, y i w ∈ grade L (d i))
    (cut : ℕ) (agg : (Ω → ℂ) → ℂ) (hzero : agg 0 = 0)
    (C : Matrix ι ι ℂ)
    (entries : ∀ i, C i i = agg fun w ↦
      berezin L (x i w * y i w * nilExp cut (q w + e w)))
    (hC : C.PosSemidef) : C = 0 := by
  apply hC.trace_eq_zero_iff.mp
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  change C i i = 0
  rw [entries]
  have hz : (fun w ↦ berezin L (x i w * y i w * nilExp cut (q w + e w))) = 0 :=
    funext fun w ↦ odd_diagonal_zero (hq w) (he w) (hd i) (hx i w) (hy i w) cut
  rw [hz, hzero]

open scoped ComplexOrder in
/-- A positive semidefinite two-point matrix on any finite family of homogeneous
odd probes with degree-preserving partners must vanish, even between probes of
different degrees. The link aggregate must send the zero function to zero, as
does normalized integration when the normalization exists. Positivity is a test
hypothesis. This does not establish reflection positivity for the model. -/
theorem positive_odd_matrix_zero {ι Ω : Type} [Fintype ι]
    (q e : Ω → Grassmann L) (hq : ∀ w, q w ∈ grade L 4) (he : ∀ w, e w ∈ grade L 8)
    (d : ι → ℕ) (hd : ∀ i, Odd (d i)) (x y : ι → Ω → Grassmann L)
    (hx : ∀ i w, x i w ∈ grade L (d i)) (hy : ∀ i w, y i w ∈ grade L (d i))
    (cut : ℕ) (agg : (Ω → ℂ) → ℂ) (hzero : agg 0 = 0)
    (C : Matrix ι ι ℂ)
    (entries : ∀ i j, C i j = agg fun w ↦
      berezin L (x i w * y j w * nilExp cut (q w + e w)))
    (hC : C.PosSemidef) : C = 0 :=
  positive_odd_completion_zero q e hq he d hd x y hx hy cut agg hzero C
    (fun i ↦ entries i i) hC

end
end SKEFTHawking.ADW.SimplicialSelection
