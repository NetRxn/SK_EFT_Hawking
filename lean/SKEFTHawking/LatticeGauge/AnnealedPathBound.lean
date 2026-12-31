import SKEFTHawking.LatticeGauge.FiniteRarity

/-!
# Annealing a finite family of paths

All events live on one probability space. The input for annealing is an upper bound on
joint bad events, including intersections across slab labels. The path sums can therefore
be averaged without factoring expectations. Geometry, a fixed-field path estimate and
the powered chessboard inequality are separate inputs.
-/

open MeasureTheory Finset

noncomputable section

namespace SKEFTHawking.LatticeGauge.AnnealedPathBound

variable {Ω I : Type*} {B : I → Set Ω} {ρ r : ℝ}

/-- One factor per distinct site. A bad site costs one, a good site costs ρ. -/
def weight (B : I → Set Ω) (ρ : ℝ) (s : Finset I) (x : Ω) : ℝ :=
  ∏ i ∈ s, ((B i).indicator (fun _ ↦ 1 - ρ) x + ρ)

open scoped Classical in
theorem weight_eq (B : I → Set Ω) (ρ : ℝ) (s : Finset I) (x : Ω) :
    weight B ρ s x = ρ ^ (s.filter fun i ↦ x ∉ B i).card := by
  rw [← prod_const, prod_filter]
  refine prod_congr rfl fun i _ ↦ ?_
  by_cases hi : x ∈ B i <;> simp [hi]

private theorem expand [DecidableEq I] (B : I → Set Ω) (ρ : ℝ) (s : Finset I) :
    weight B ρ s = fun x ↦ ∑ t ∈ s.powerset,
      (⋂ i ∈ t, B i).indicator (fun _ ↦ (1 - ρ) ^ t.card * ρ ^ (s \ t).card) x := by
  classical
  funext x
  rw [weight, prod_add]
  refine sum_congr rfl fun t _ ↦ ?_
  simp only [Set.indicator, prod_ite_zero, prod_const, Set.mem_iInter]
  split <;> simp_all

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem measurable_joint (hm : ∀ i, MeasurableSet (B i)) (t : Finset I) :
    MeasurableSet (⋂ i ∈ t, B i) := t.measurableSet_biInter fun i _ ↦ hm i

theorem integrable_weight (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : ∀ i, MeasurableSet (B i)) (ρ : ℝ) (s : Finset I) :
    Integrable (weight B ρ s) μ := by
  classical
  rw [expand]
  exact integrable_finsetSum _ fun t _ ↦
    (integrable_const _).indicator (measurable_joint hm t)

/-- Only subsets of the selected sites need joint rarity. The empty selection is allowed. -/
theorem integral_weight_le (hm : ∀ i, MeasurableSet (B i)) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (s : Finset I) (joint : ∀ t ⊆ s, μ.real (⋂ i ∈ t, B i) ≤ r ^ t.card) :
    (∫ x, weight B ρ s x ∂μ) ≤ (ρ + (1 - ρ) * r) ^ s.card := by
  classical
  rw [expand, integral_finsetSum, add_comm ρ, ← prod_const, prod_add]
  · refine sum_le_sum fun t ht ↦ ?_
    rw [integral_indicator_const _ (measurable_joint hm t), smul_eq_mul, prod_const,
      prod_const, mul_pow]
    have hn := sub_nonneg.mpr hρ'
    exact (mul_le_mul_of_nonneg_right (joint t (mem_powerset.mp ht))
      (by positivity)).trans_eq (by ring)
  · exact fun t _ ↦ (integrable_const _).indicator (measurable_joint hm t)

/-- Correlation check. Reusing an event at two labels adds the variance term
r(1-r)(1-ρ)² above the product of marginal means, with r the event probability. -/
theorem repeated_event (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A : Set Ω} (hA : MeasurableSet A) (ρ : ℝ) :
    (∫ x, weight (fun _ : Bool ↦ A) ρ univ x ∂μ) =
      (ρ + (1 - ρ) * μ.real A) ^ 2 + μ.real A * (1 - μ.real A) * (1 - ρ) ^ 2 := by
  have he : weight (fun _ : Bool ↦ A) ρ univ =
      fun x ↦ ρ ^ 2 + A.indicator (fun _ ↦ 1 - ρ ^ 2) x := by
    funext x
    by_cases hx : x ∈ A <;> simp [weight, hx]
  rw [he, integral_add (integrable_const _) ((integrable_const _).indicator hA),
    integral_indicator_const _ hA, smul_eq_mul, integral_const, probReal_univ, one_smul]
  ring

section Packing

variable {V : Type*} {C : ℕ}

open scoped Classical in
/-- The overlap budget includes the box itself, even if its witness set is empty. -/
def Overlap (box : I → Finset V) (C : ℕ) : Prop :=
  ∀ (s : Finset I) (i : I), i ∈ s →
    (s.filter fun j ↦ j = i ∨ ¬Disjoint (box j) (box i)).card ≤ C

/-- A largest disjoint subfamily covers the original family by its neighborhoods.
The integer inequality retains the ceiling in the lower bound on its size. -/
theorem packing {box : I → Finset V} (overlap : Overlap box C) (s : Finset I) :
    ∃ t ⊆ s, (t : Set I).PairwiseDisjoint box ∧ s.card ≤ t.card * C := by
  classical
  let good := s.powerset.filter fun t : Finset I ↦ (t : Set I).PairwiseDisjoint box
  have h0 : ∅ ∈ good := by simp [good]
  obtain ⟨t, ht, hmax⟩ := exists_max_image good card ⟨∅, h0⟩
  obtain ⟨hts, hd⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp hts
  refine ⟨t, sub, hd, ?_⟩
  let near := fun i ↦ s.filter fun j ↦ j = i ∨ ¬Disjoint (box j) (box i)
  have cover : s ⊆ t.biUnion near := by
    intro j hj
    by_contra hn
    have far (i) (hi : i ∈ t) : j ≠ i ∧ Disjoint (box j) (box i) := by
      by_contra! h
      exact hn (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hj, or_iff_not_imp_left.mpr h⟩⟩)
    have hjt : j ∉ t := fun h ↦ (far j h).1 rfl
    have ins : insert j t ∈ good := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hj sub), ?_⟩
      rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem (show j ∉ (t : Set I) from hjt)]
      exact ⟨hd, fun i hi ↦ (far i hi).2⟩
    have h := hmax _ ins
    rw [card_insert_of_notMem hjt] at h
    omega
  exact (card_le_card cover).trans (card_biUnion_le_card_mul t near C
    fun i hi ↦ overlap s i (sub hi))

/-- It suffices to control disjoint boxes. Writing the parameter requirement as
q ≤ r^C avoids taking roots and works at r = 0. -/
theorem joint_of_packing {box : I → Finset V} (overlap : Overlap box C)
    {q : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (hr' : r ≤ 1) (small : q ≤ r ^ C)
    (disjoint : ∀ t : Finset I, (t : Set I).PairwiseDisjoint box →
      μ.real (⋂ i ∈ t, B i) ≤ q ^ t.card)
    (s : Finset I) : μ.real (⋂ i ∈ s, B i) ≤ r ^ s.card := by
  obtain ⟨t, sub, hd, hc⟩ := packing overlap s
  have h : (⋂ i ∈ s, B i) ⊆ ⋂ i ∈ t, B i := by
    simp only [Set.subset_def, Set.mem_iInter]
    exact fun _ hx i hi ↦ hx i (sub hi)
  refine (measureReal_mono h).trans ((disjoint t hd).trans ?_)
  refine (pow_le_pow_left₀ hq small t.card).trans ?_
  rw [← pow_mul, Nat.mul_comm]
  exact pow_le_pow_of_le_one hr hr' hc

/-- For disjoint boxes, union bound over one witness per box. Injectivity of each
choice is what permits using exactly t.card distinct witnesses in the joint estimate. -/
theorem disjoint_box_bound {box : I → Finset V} {A : V → Set Ω} {N : ℕ}
    (size : ∀ i, (box i).card ≤ N) (witness : ∀ i, B i ⊆ ⋃ v ∈ box i, A v)
    {q : ℝ} (hq : 0 ≤ q)
    (rare : ∀ u : Finset V, μ.real (⋂ v ∈ u, A v) ≤ q ^ u.card)
    (t : Finset I) (hd : (t : Set I).PairwiseDisjoint box) :
    μ.real (⋂ i ∈ t, B i) ≤ (min 1 (N * q)) ^ t.card := by
  classical
  rcases le_total 1 (N * q) with h | h
  · simp [min_eq_left h]
  rw [min_eq_right h]
  let F := ∀ i : t, ↥(box i)
  let chosen (f : F) := univ.image fun i : t ↦ (f i : V)
  have hc (f : F) : (chosen f).card = t.card := by
    have hinj : Function.Injective (fun i : t ↦ (f i : V)) := by
      intro i j hij
      dsimp at hij
      apply Subtype.ext
      exact hd.elim i.property j.property fun hdis ↦
        disjoint_left.mp hdis (f i).property (by rw [hij]; exact (f j).property)
    unfold chosen
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe]
  have cover : (⋂ i ∈ t, B i) ⊆ ⋃ f : F, ⋂ v ∈ chosen f, A v := by
    intro x hx
    simp only [Set.mem_iInter] at hx
    have hw (i : t) : ∃ v : ↥(box i), x ∈ A v := by
      obtain ⟨v, hv⟩ := Set.mem_iUnion.mp (witness i (hx i i.property))
      obtain ⟨hv', ha⟩ := Set.mem_iUnion.mp hv
      exact ⟨⟨v, hv'⟩, ha⟩
    choose f hf using hw
    refine Set.mem_iUnion.mpr ⟨f, ?_⟩
    simp only [Set.mem_iInter]
    intro v hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    exact hf i
  have nf : Fintype.card F ≤ N ^ t.card := by
    unfold F
    rw [Fintype.card_pi]
    simpa using prod_le_pow_card univ (fun i : t ↦ Fintype.card ↥(box i)) N
      (fun i _ ↦ by simpa using size i)
  refine (measureReal_mono cover).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  calc
    _ ≤ ∑ _f : F, q ^ t.card := sum_le_sum fun f _ ↦ by simpa only [hc] using rare (chosen f)
    _ ≤ _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast nf) (pow_nonneg hq _)

/-- A sufficient chessboard input on the underlying witnesses (for instance cubes).
The all-bad probability P and the powered estimate must be supplied for the same law.
For D by D boxes one may take N = D² when the witness count permits it. -/
theorem joint_of_chessboard {box : I → Finset V} {A : V → Set Ω} {N M : ℕ}
    (overlap : Overlap box C) (size : ∀ i, (box i).card ≤ N)
    (witness : ∀ i, B i ⊆ ⋃ v ∈ box i, A v)
    {P q : ℝ} (hM : M ≠ 0) (hP : 0 ≤ P) (hq : 0 ≤ q) (hall : P ≤ q ^ M)
    (chessboard : ∀ u : Finset V, μ.real (⋂ v ∈ u, A v) ^ M ≤ P ^ u.card)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (small : min 1 (N * min 1 q) ≤ r ^ C)
    (s : Finset I) : μ.real (⋂ i ∈ s, B i) ≤ r ^ s.card := by
  refine joint_of_packing overlap (by positivity) hr hr' small
    (disjoint_box_bound size witness (by positivity) ?_) s
  exact fun u ↦ FiniteRarity.powered_rarity hM measureReal_nonneg measureReal_le_one hP hq
    hall (chessboard u)

end Packing

/-- A choice of at most sixteen starts and eight continuations per further site
suffices when the encoding distinguishes all paths of the given length. -/
theorem count_of_encoding {A : Type*} [Fintype A] (len : A → ℕ) (ℓ : ℕ)
    (code : {p // len p = ℓ} ↪ Fin 16 × (Fin (ℓ - 1) → Fin 8)) :
    (univ.filter fun p ↦ len p = ℓ).card ≤ 16 * 8 ^ (ℓ - 1) := by
  simpa [Fintype.card_subtype, Fintype.card_fun] using Fintype.card_le_of_embedding code

/-- Count paths of positive length from bounds on starting sites and local branching.
The ordered walk must identify the path within its length class. No injectivity of
the map sending a path to its unordered set of sites is required. -/
theorem count_of_walks {A : Type*} [Fintype A] (len : A → ℕ) (n : ℕ)
    (start : Finset I) (next : I → Finset I) (hstart : start.card ≤ 16)
    (hnext : ∀ i, (next i).card ≤ 8)
    (walk : {p // len p = n + 1} ↪ (Fin (n + 1) → I))
    (first : ∀ p, walk p 0 ∈ start)
    (step : ∀ p (i : Fin n), walk p i.succ ∈ next (walk p i.castSucc)) :
    (univ.filter fun p ↦ len p = n + 1).card ≤ 16 * 8 ^ n := by
  obtain ⟨init⟩ : Nonempty (↥start ↪ Fin 16) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hstart)
  have label (i : I) : Nonempty (↥(next i) ↪ Fin 8) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hnext i)
  let edge (i : I) := (label i).some
  let code (p : {p // len p = n + 1}) : Fin 16 × (Fin n → Fin 8) :=
    (init ⟨walk p 0, first p⟩,
      fun i ↦ edge (walk p i.castSucc) ⟨walk p i.succ, step p i⟩)
  have unique (a b c d : I) (hc : c ∈ next a) (hd : d ∈ next b) (hab : a = b)
      (he : edge a ⟨c, hc⟩ = edge b ⟨d, hd⟩) : c = d := by
    subst b
    exact congrArg Subtype.val ((edge a).injective he)
  have inj : Function.Injective code := by
    intro p q he
    apply walk.injective
    funext i
    induction i using Fin.induction with
    | zero => exact congrArg Subtype.val (init.injective (congrArg Prod.fst he))
    | succ i ih =>
      exact unique _ _ _ _ (step p i) (step q i) ih (congrFun (congrArg Prod.snd he) i)
  exact count_of_encoding len (n + 1) ⟨code, inj⟩

/-- Group paths by their number of distinct unseeded sites. At positive length ℓ the
count bound is exactly 2 · 8^ℓ. A finite interval ending above every length suffices. -/
theorem path_sum_le {A : Type*} [Fintype A] (len : A → ℕ) {k : ℕ} (hk : 1 ≤ k)
    (lower : ∀ p, k ≤ len p)
    (count : ∀ ℓ ≥ k, (univ.filter fun p ↦ len p = ℓ).card ≤ 16 * 8 ^ (ℓ - 1))
    {w α : ℝ} (hw : 0 ≤ w) (hα : 8 * w ≤ α) (hlt : α < 1) :
    ∑ p, w ^ len p ≤ 2 * α ^ k / (1 - α) := by
  have h0 : 0 ≤ α := le_trans (by positivity) hα
  let L := univ.sup len + 1
  have mem : ∀ p ∈ univ, len p ∈ Ico k L := fun p hp ↦
    mem_Ico.mpr ⟨lower p, Nat.lt_succ_of_le (le_sup hp)⟩
  rw [← sum_fiberwise_of_maps_to mem]
  calc
    _ ≤ ∑ ℓ ∈ Ico k L, 2 * α ^ ℓ := by
      refine sum_le_sum fun ℓ hℓ ↦ ?_
      have h := (mem_Ico.mp hℓ).1
      have hc : ((univ.filter fun p ↦ len p = ℓ).card : ℝ) ≤ 2 * 8 ^ ℓ := by
        have he : 16 * 8 ^ (ℓ - 1) = 2 * 8 ^ ℓ := by
          cases ℓ with
          | zero => omega
          | succ n => simp only [Nat.succ_sub_one, pow_succ]; ring
        exact_mod_cast (count ℓ h).trans_eq he
      calc
        _ = ((univ.filter fun p ↦ len p = ℓ).card : ℝ) * w ^ ℓ := by
          rw [← nsmul_eq_mul, ← sum_const]
          exact sum_congr rfl fun _ hp ↦ by rw [(mem_filter.mp hp).2]
        _ ≤ 2 * 8 ^ ℓ * w ^ ℓ := mul_le_mul_of_nonneg_right hc (pow_nonneg hw _)
        _ ≤ _ := by
          rw [mul_assoc, ← mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hα ℓ) (by norm_num)
    _ ≤ _ := by
      rw [← mul_sum, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one h0 hlt) (by norm_num)

/-- The maximum occurs at the two upper endpoints. -/
theorem alpha_le (hρ : ρ ≤ 1 / 16) (hr : r ≤ 1 / 32) :
    8 * (ρ + (1 - ρ) * r) ≤ 47 / 64 := by
  have h : 0 ≤ 1 - ρ := by linarith
  linarith [mul_le_mul_of_nonneg_left hr h]

section Slabs

variable {J : Type*} [Fintype J] {X P : J → Type*} [∀ j, Fintype (P j)]
  {bad : (Σ j, X j) → Set Ω}

/-- A path identifier in each slab specifies a finite set of visited unseeded sites.
Different identifiers may have the same set. The slab label distinguishes sites. -/
def pathProduct (bad : (Σ j, X j) → Set Ω) (ρ : ℝ)
    (sites : ∀ j, P j → Finset (X j)) (x : Ω) : ℝ :=
  ∏ j, ∑ p, weight (fun i ↦ bad ⟨j, i⟩) ρ (sites j p) x

omit [MeasurableSpace Ω] in
private theorem pathProduct_eq [DecidableEq J] (bad : (Σ j, X j) → Set Ω) (ρ : ℝ)
    (sites : ∀ j, P j → Finset (X j)) :
    pathProduct bad ρ sites = fun x ↦
      ∑ p : ∀ j, P j, weight bad ρ (univ.sigma fun j ↦ sites j (p j)) x := by
  funext x
  rw [pathProduct, Fintype.prod_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  simp only [weight, prod_sigma]

theorem integrable_pathProduct (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : ∀ i, MeasurableSet (bad i)) (ρ : ℝ) (sites : ∀ j, P j → Finset (X j)) :
    Integrable (pathProduct bad ρ sites) μ := by
  classical
  rw [pathProduct_eq]
  exact integrable_finsetSum _ fun _ _ ↦ integrable_weight μ hm ρ _

/-- Expand over one path per slab, apply the joint bound once to each tagged union,
then refactor the deterministic sum. No independence of slab events is required. -/
theorem integral_pathProduct_le (hm : ∀ i, MeasurableSet (bad i))
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (joint : ∀ t : Finset (Σ j, X j), μ.real (⋂ i ∈ t, bad i) ≤ r ^ t.card)
    (sites : ∀ j, P j → Finset (X j)) :
    (∫ x, pathProduct bad ρ sites x ∂μ) ≤
      ∏ j, ∑ p, (ρ + (1 - ρ) * r) ^ (sites j p).card := by
  classical
  rw [pathProduct_eq, integral_finsetSum _ (fun _ _ ↦ integrable_weight μ hm ρ _),
    Fintype.prod_sum]
  refine sum_le_sum fun p _ ↦ ?_
  rw [prod_pow_eq_pow_sum, ← card_sigma]
  exact integral_weight_le hm hρ hρ' _ fun t _ ↦ joint t

/-- The common ratio α may be the exact value or a uniform upper bound.
The exponent is the number of distinct slab labels. -/
theorem integral_pathProduct_tail (hm : ∀ i, MeasurableSet (bad i))
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hr : 0 ≤ r)
    (joint : ∀ t : Finset (Σ j, X j), μ.real (⋂ i ∈ t, bad i) ≤ r ^ t.card)
    (sites : ∀ j, P j → Finset (X j)) {k : ℕ} (hk : 1 ≤ k)
    (lower : ∀ j p, k ≤ (sites j p).card)
    (count : ∀ j, ∀ ℓ ≥ k,
      (univ.filter fun p ↦ (sites j p).card = ℓ).card ≤ 16 * 8 ^ (ℓ - 1))
    {α : ℝ} (hα : 8 * (ρ + (1 - ρ) * r) ≤ α) (hlt : α < 1) :
    (∫ x, pathProduct bad ρ sites x ∂μ) ≤ (2 * α ^ k / (1 - α)) ^ Fintype.card J := by
  refine (integral_pathProduct_le hm hρ hρ' joint sites).trans ?_
  have hw := add_nonneg hρ (mul_nonneg (sub_nonneg.mpr hρ') hr)
  rw [← card_univ, ← prod_const]
  exact prod_le_prod₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦ pow_nonneg hw _)
    fun j _ ↦ path_sum_le _ hk (lower j) (count j) hw hα hlt

open scoped Classical in
omit [MeasurableSpace Ω] in
/-- Transfer a separate fixed-field bound on each nonnegative slab quantity. -/
theorem prod_le_pathProduct (sites : ∀ j, P j → Finset (X j)) (x : Ω)
    {K : J → ℝ} (hK : ∀ j, 0 ≤ K j)
    (fixed : ∀ j, K j ≤ ∑ p, ρ ^ ((sites j p).filter fun i ↦ x ∉ bad ⟨j, i⟩).card) :
    ∏ j, K j ≤ pathProduct bad ρ sites x := by
  unfold pathProduct
  exact prod_le_prod₀ (fun j _ ↦ hK j) fun j _ ↦ by simpa only [weight_eq] using fixed j

/-- Uniform geometric decay for a dominated scalar observable. Domination also gives
integrability. The factor 8 comes from 2 / (1 - 3/4). -/
theorem abs_integral_le (hm : ∀ i, MeasurableSet (bad i))
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1 / 16) (hr : 0 ≤ r) (hr' : r ≤ 1 / 32)
    (joint : ∀ t : Finset (Σ j, X j), μ.real (⋂ i ∈ t, bad i) ≤ r ^ t.card)
    (sites : ∀ j, P j → Finset (X j)) {k : ℕ} (hk : 1 ≤ k)
    (lower : ∀ j p, k ≤ (sites j p).card)
    (count : ∀ j, ∀ ℓ ≥ k,
      (univ.filter fun p ↦ (sites j p).card = ℓ).card ≤ 16 * 8 ^ (ℓ - 1))
    {g : Ω → ℝ} (hg : AEStronglyMeasurable g μ)
    (dom : ∀ᵐ x ∂μ, |g x| ≤ pathProduct bad ρ sites x) :
    |∫ x, g x ∂μ| ≤ (8 * (3 / 4) ^ k) ^ Fintype.card J := by
  have hi := integrable_pathProduct μ hm ρ sites
  have ig := hi.mono' hg (by simpa only [Real.norm_eq_abs] using dom)
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae ig.abs hi dom).trans ?_)
  have hα := (alpha_le hρ' hr').trans (show (47 : ℝ) / 64 ≤ 3 / 4 by norm_num)
  refine (integral_pathProduct_tail hm hρ (by linarith) hr joint sites hk lower count hα
    (by norm_num)).trans_eq ?_
  congr 1
  ring

end Slabs

/-- Absorb the prefactor for large separations. The geometric lower bound on k
is an input. For instance d ≥ R - 1 and k ≥ d/(2s) - 1 - w allow b = 1 + w + 1/(2s).
The rate log(4/3)/(4s) is positive for s > 0. -/
theorem tail_le_exp {k : ℕ} (T : ℕ) {R s b : ℝ} (hs : 0 < s)
    (hk : R / (2 * s) - b ≤ k) (large : 4 * s * (b + 8) ≤ R) :
    (8 * ((3 : ℝ) / 4) ^ k) ^ T ≤ Real.exp (-(Real.log (4 / 3) / (4 * s)) * R * T) := by
  have hlarge : b + 8 ≤ R / (4 * s) := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact large
  have hlen : R / (4 * s) + 8 ≤ k := by
    have he : R / (2 * s) = 2 * (R / (4 * s)) := by ring
    linarith
  have hp : Real.log 8 ≤ 8 * Real.log (4 / 3) := by
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num),
      show (8 : ℝ) = (8 : ℕ) by norm_num, Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    norm_num
  rw [mul_comm _ (T : ℝ), Real.exp_natCast_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [← Real.exp_log (show (0 : ℝ) < 8 by norm_num),
    ← Real.exp_log (show (0 : ℝ) < 3 / 4 by norm_num), ← Real.exp_natCast_mul,
    ← Real.exp_add, Real.exp_le_exp, show (3 : ℝ) / 4 = (4 / 3 : ℝ)⁻¹ by norm_num,
    Real.log_inv]
  have h := mul_le_mul_of_nonneg_right hlen (Real.log_pos (show (1 : ℝ) < 4 / 3 by norm_num)).le
  rw [show -(Real.log (4 / 3) / (4 * s)) * R = -(R / (4 * s)) * Real.log (4 / 3) by ring]
  linarith

end SKEFTHawking.LatticeGauge.AnnealedPathBound
