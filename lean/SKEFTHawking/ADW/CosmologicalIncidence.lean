import SKEFTHawking.ADW.BerezinSiteDegree
import SKEFTHawking.ADW.FiniteGrassmannLinkSymmetry

/-!
# Incidences of finite cosmological coframe words

Necessary conditions on an individual nonzero Berezin–Haar integral. The word is
already expanded into forward and backward pieces. No positivity, noncancellation
or identification of a sum of these words with a full partition function is used.
-/

namespace SKEFTHawking.ADW.Incidence
open MeasureTheory FiniteGrassmannCoframe FiniteGrassmannLinkSymmetry
open FiniteGrassmannDiracBerezin SiteFactor
open scoped SKEFTHawking.ADW.FiniteGrassmannEvaluation
noncomputable section

/-- Local counting data, with incoming counts indexed by the corresponding outgoing sign. -/
structure Counts (L : Torus) where
  m : Site L → ℕ
  f : Site L → Fin 4 → ℕ
  b : Site L → Fin 4 → ℕ
  own : ∀ x i, f x i + b x i = m x
  parity : ∀ x i, Even (f x i + b (forward L x i) i)
  sat : ∀ x, 4 * m x + (∑ i, (b (forward L x i) i + f (backward L x i) i)) = 8

namespace Counts
variable {L : Torus} (C : Counts L)

def incoming (x : Site L) (i : Fin 4) :=
  C.b (forward L x i) i + C.f (backward L x i) i

theorem bound (x : Site L) : C.m x ≤ 2 := by
  have := C.sat x
  omega

theorem localRule (x : Site L) (i : Fin 4) :
    (C.m x = 1 → C.f x i = C.b (forward L x i) i ∧
      C.b x i = C.f (backward L x i) i) ∧
    (C.m x = 2 → (C.f x i = 2 ∨ C.b x i = 2) ∧ incoming C x i = 0) := by
  have hs : 4 * C.m x + ∑ j, incoming C x j = 8 := C.sat x
  have ho := C.own x i
  obtain ⟨k,hk⟩ := C.parity x i
  obtain ⟨l,hl⟩ := C.parity (backward L x i) i
  rw [forward_backward] at hl
  constructor
  · intro h
    have lower (j : Fin 4) : 1 ≤ incoming C x j := by
      have := C.own x j
      obtain ⟨a,ha⟩ := C.parity x j
      obtain ⟨b,hb⟩ := C.parity (backward L x j) j
      rw [forward_backward] at hb
      unfold incoming
      omega
    have eq : incoming C x i = 1 := by
      by_contra hne
      have hlt : (∑ _j : Fin 4, (1 : ℕ)) < ∑ j, incoming C x j :=
        Finset.sum_lt_sum (fun j _ ↦ lower j) ⟨i, Finset.mem_univ _, lt_of_le_of_ne (lower i) (Ne.symm hne)⟩
      simp at hlt
      omega
    unfold incoming at eq
    omega
  · intro h
    have hh : incoming C x i ≤ ∑ j, incoming C x j :=
      Finset.single_le_sum (f := incoming C x) (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hz : incoming C x i = 0 := by omega
    unfold incoming at hz ⊢
    omega

theorem target (x : Site L) (i : Fin 4) (h : C.m x = 2) :
    (C.f x i = 2 → C.m (forward L x i) = 0) ∧
    (C.b x i = 2 → C.m (backward L x i) = 0) := by
  have hi := ((C.localRule x i).2 h).2
  unfold incoming at hi
  constructor
  · have hb := C.bound (forward L x i)
    have ⟨h₁,h₂⟩ := C.localRule (forward L x i) i
    unfold incoming at h₂
    rw [backward_forward] at h₁ h₂
    omega
  · have hb := C.bound (backward L x i)
    have ⟨h₁,h₂⟩ := C.localRule (backward L x i) i
    unfold incoming at h₂
    rw [forward_backward] at h₁ h₂
    omega

theorem empty (x : Site L) (hx : C.m x = 0) :
    (∑ i, (C.b (forward L x i) i / 2 + C.f (backward L x i) i / 2)) = 4 := by
  have he (i : Fin 4) : incoming C x i =
      2 * (C.b (forward L x i) i / 2 + C.f (backward L x i) i / 2) := by
    have := C.own x i
    obtain ⟨k,hk⟩ := C.parity x i
    obtain ⟨l,hl⟩ := C.parity (backward L x i) i
    rw [forward_backward] at hl
    unfold incoming
    omega
  have hs : 4 * C.m x + ∑ j, incoming C x j = 8 := C.sat x
  simp_rw [he, ← Finset.mul_sum] at hs
  omega
end Counts

namespace Counts
variable {L : Torus} (C : Counts L)

def doubled : Finset (Site L) := Finset.univ.filter fun x ↦ C.m x = 2
def vacant : Finset (Site L) := Finset.univ.filter fun x ↦ C.m x = 0

theorem separate : Disjoint C.doubled C.vacant := by
  simp [Finset.disjoint_left, doubled, vacant]
  grind

theorem double_mem (x : C.doubled) : C.m x = 2 := (Finset.mem_filter.mp x.property).2

def dest (p : C.doubled × Fin 4) : C.vacant :=
  ⟨if C.f p.1 p.2 = 2 then forward L p.1 p.2 else backward L p.1 p.2, by
    have h := C.double_mem p.1
    have ht := C.target p.1 p.2 h
    simp only [vacant, Finset.mem_filter, Finset.mem_univ, true_and]
    split
    · exact ht.1 ‹_›
    · exact ht.2 (((C.localRule p.1 p.2).2 h).1.resolve_left ‹_›)⟩

theorem step (x : C.doubled) (i : Fin 4) :
    (C.dest (x,i)).val = forward L x i ∨ (C.dest (x,i)).val = backward L x i := by
  simp only [dest]
  split <;> simp

theorem contribution (x : C.doubled) (i : Fin 4) (e : C.vacant) :
    (if C.dest (x,i) = e then 1 else 0 : ℕ) =
      (if x.val = forward L e i then C.b x i / 2 else 0) +
      (if x.val = backward L e i then C.f x i / 2 else 0) := by
  have hf : forward L x i = e.val ↔ x.val = backward L e i := by
    constructor
    · intro h
      rw [← h, backward_forward]
    · intro h
      rw [h, forward_backward]
  have hb : backward L x i = e.val ↔ x.val = forward L e i := by
    constructor
    · intro h
      rw [← h, forward_backward]
    · intro h
      rw [h, backward_forward]
  have hm := C.double_mem x
  have ho := C.own x i
  rcases ((C.localRule x i).2 hm).1 with h | h
  · have hz : C.b x i = 0 := by omega
    simp [Subtype.ext_iff, dest, h, hz, hf]
  · have hz : C.f x i = 0 := by omega
    simp [Subtype.ext_iff, dest, h, hz, hb]

theorem sum_hit (y : Site L) (f : Site L → ℕ) (h : f y ≤ C.m y) :
    (∑ x : C.doubled, if x.val = y then f x / 2 else 0) = f y / 2 := by
  rw [← Finset.sum_subtype C.doubled (p := fun x ↦ x ∈ C.doubled) (fun _ ↦ Iff.rfl)
    (fun x ↦ if x = y then f x / 2 else 0)]
  by_cases hy : y ∈ C.doubled
  · simp [hy]
  · have := C.bound y
    have hm : C.m y ≠ 2 := by simpa [doubled] using hy
    simp [hy, show f y / 2 = 0 by omega]

/-- Each empty site receives four incidences. Axes can repeat. -/
theorem degree (e : C.vacant) : Fintype.card {p // C.dest p = e} = 4 := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  have he : C.m e = 0 := (Finset.mem_filter.mp e.property).2
  refine Eq.trans ?_ (C.empty e he)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [C.contribution, Finset.sum_add_distrib]
  exact congrArg₂ (· + ·)
    (C.sum_hit (forward L e i) (fun x ↦ C.b x i) (by
      have := C.own (forward L e i) i
      omega))
    (C.sum_hit (backward L e i) (fun x ↦ C.f x i) (by
      have := C.own (backward L e i) i
      omega))

end Counts

variable {L : Torus}

/-- The site across the chosen oriented step. -/
def other (u : Use L) : Site L :=
  if u.fwd then forward L u.site u.axis else backward L u.site u.axis

def hit (x y : Site L) : ℕ := if x = y then 1 else 0

def degreeAt (x : Site L) : List (Use L) → ℕ
  | [] => 0
  | u :: w => hit x u.site + hit x (other u) + degreeAt x w

def weight (w : List (Use L)) : ℂ :=
  ∫ U, berezin L ((w.map (Use.value U)).prod) ∂linkHaar L

theorem rescale_cross (x y z : Site L) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    rescale L x 2 (bilinear L y z A) =
      (2 : ℂ) ^ (hit x y + hit x z) • bilinear L y z A := by
  simp only [bilinear, map_sum, map_smul, pair, map_mul, rescale_theta, smul_mul_assoc,
    mul_smul_comm, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [hit, pow_add, apply_ite (fun n : ℕ ↦ (2 : ℂ) ^ n), pow_one, pow_zero]
  simp only [mul_comm]

theorem rescale_use (x : Site L) (u : Use L) (U : Links L) :
    rescale L x 2 (u.value U) = (2 : ℂ) ^ (hit x u.site + hit x (other u)) • u.value U := by
  unfold Use.value other
  cases u.fwd <;>
    simp only [Bool.false_eq_true, ↓reduceIte, forwardPart, backwardPart, map_smul, map_sub,
      rescale_cross, add_comm (hit x u.site), ← smul_sub] <;>
    exact smul_comm _ _ _

theorem rescale_word (x : Site L) (w : List (Use L)) (U : Links L) :
    rescale L x 2 ((w.map (Use.value U)).prod) =
      (2 : ℂ) ^ degreeAt x w • (w.map (Use.value U)).prod := by
  induction w with
  | nil => simp [degreeAt]
  | cons u w ih =>
    rw [List.map_cons, List.prod_cons, map_mul, rescale_use, ih, smul_mul_assoc,
      mul_smul_comm, smul_smul, degreeAt, pow_add _ (_ + _)]

/-- Both endpoints contribute, even when the periodic step is a loop. -/
theorem saturation {w : List (Use L)} (hn : weight w ≠ 0) (x : Site L) :
    degreeAt x w = 8 := by
  by_contra h
  apply hn
  have hz (U : Links L) : berezin L ((w.map (Use.value U)).prod) = 0 := by
    by_contra hh
    exact h (site_degree_eq_eight L x hh (rescale_word x w U))
  simp [weight, hz]


/-- Anchor and direction counts with multiplicity, including repeated vertices. -/
def uses (s : Bool) (x : Site L) (i : Fin 4) : List (Use L) → ℕ
  | [] => 0
  | u :: w => (if i = u.axis then if s = u.fwd then hit x u.site else 0 else 0) + uses s x i w

theorem hit_forward (x y : Site L) (i : Fin 4) :
    hit (forward L x i) y = hit x (backward L y i) := by
  have h : forward L x i = y ↔ x = backward L y i := by
    constructor
    · rintro rfl
      rw [backward_forward]
    · rintro rfl
      rw [forward_backward]
  simp [hit, h]

theorem hit_backward (x y : Site L) (i : Fin 4) :
    hit (backward L x i) y = hit x (forward L y i) := by
  simpa [hit, eq_comm] using hit_forward y x i

theorem degree_split (x : Site L) (w : List (Use L)) :
    degreeAt x w = (∑ i, (uses true x i w + uses false x i w)) +
      ∑ i, (uses false (forward L x i) i w + uses true (backward L x i) i w) := by
  induction w with
  | nil => simp [degreeAt, uses]
  | cons u w ih =>
    rw [degreeAt, ih]
    rcases u with ⟨y,j,k,s⟩
    cases s <;> simp [other, uses, Finset.sum_add_distrib, hit_forward, hit_backward] <;> omega

theorem link_split (x : Site L) (i : Fin 4) (w : List (Use L)) :
    (w.countP fun u ↦ decide (u.link = (x,i))) =
      uses true x i w + uses false (forward L x i) i w := by
  induction w with
  | nil => simp [uses]
  | cons u w ih =>
    rw [List.countP_cons, ih]
    rcases u with ⟨y,j,k,s⟩
    cases s <;> simp [Use.link, uses, hit_forward] <;> simp [hit] <;> grind

theorem link_parity {w : List (Use L)} (hn : weight w ≠ 0) (x : Site L) (i : Fin 4) :
    Even (uses true x i w + uses false (forward L x i) i w) := by
  rw [← link_split, ← Nat.not_odd_iff_even]
  intro h
  exact hn (even_use_rule L w (x,i) h)

/-- Axis order of a cosmological monomial. Internal indices are unrestricted, so
the necessary condition also covers terms with vanishing alternating coefficient. -/
inductive Pure : List (Use L) → List (Site L) → Prop
  | nil : Pure [] []
  | vertex {w v} (x : Site L) (i j k l : Fin 4) (a b d e : Bool) (h : Pure w v) :
      Pure (⟨x,0,i,a⟩ :: ⟨x,1,j,b⟩ :: ⟨x,2,k,d⟩ :: ⟨x,3,l,e⟩ :: w) (x :: v)

variable {w : List (Use L)} {v : List (Site L)}

theorem per_axis (hp : Pure w v) (x : Site L) (i : Fin 4) :
    uses true x i w + uses false x i w = v.count x := by
  induction hp with
  | nil => simp [uses]
  | @vertex w v y j k l m a b d e _ ih =>
    rw [List.count_cons, ← ih]
    fin_cases i <;> simp [uses, hit] <;> grind

/-- The local incidence constraints follow from the nonzero integral. -/
def counts (hp : Pure w v) (hn : weight w ≠ 0) : Counts L where
  m x := v.count x
  f x i := uses true x i w
  b x i := uses false x i w
  own := per_axis hp
  parity := link_parity hn
  sat x := by
    have h := saturation hn x
    simpa [degree_split, per_axis hp] using h

theorem repeated_anchor (hp : Pure w v) (x : Site L) (h : 3 ≤ v.count x) :
    weight w = 0 := by
  by_contra hn
  have hb : v.count x ≤ 2 := (counts hp hn).bound x
  omega

end
end SKEFTHawking.ADW.Incidence
