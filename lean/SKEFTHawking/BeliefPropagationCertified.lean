import Mathlib

/-!
# Belief propagation with certified marginals on graphs with cycles

The model is the Ising model with arbitrary real couplings `J i j` and fields `θ i` on a finite set
of vertices; every strictly positive binary pairwise model has this form up to a constant. Messages
are half log-odds: `h k p` is the message that `k` sends towards `p` before the edge `k p` acts.

## Main results

* `exists_cavity`: the exact half log-odds of a spin obey the belief-propagation recursion with `v`
  removed, up to a change of the fields next to `v`.
* `abs_logOdds_sub_belief_le`: at every fixed point, for every graph and every coupling, the error
  of a belief is at most a finite sum over walks from the vertex that first close a cycle at their
  last step, each weighted by `2 |J|` on the last edge and `tanh |J|` on the others.
* `abs_logOdds_sub_belief_le_pow`: if `|J| ≤ b`, all degrees are at most `D + 1`,
  `α = D tanh b ≤ 1`, and no such walk from `v` is shorter than `g ≥ 2`, the error is at most
  `2 b (D + 1) α ^ (g - 1)`.
* `belief_propagation_certified`: for `α < 1` the parallel update converges from every start to one
  fixed point, and the error of the marginal probability is at most
  `tanh (b (D + 1) α ^ (g - 1))`.
* `complete_four_certified`: an instance on the complete graph on four vertices.
* `closesAfter_of_le_egirth`, `closesAfter_of_isAcyclic_ball`: `g` may be the girth, or `r + 3` when
  the ball of radius `r` around `v` is acyclic.

## Compared with a trivial bound

`abs_logOdds_sub_belief_le_trivial` uses nothing about the messages: both numbers lie within
`b (D + 1)` of the field, so they differ by at most `2 b (D + 1)`. The certified bound is that number
times `α ^ (g - 1)`, and `g ≥ 3` always (`closesAfter_three`), so it is strictly smaller for every
model with `0 < α < 1` (`certified_lt_trivial`, `certified_prob_lt_trivial`). At `α = 1` the
two agree, and for `α > 1` no power bound is proved; the walk sum still applies and may be smaller.

## Sources

The mathematics is known.

* Convergence for `(maximal degree - 1) * max tanh |J| < 1`: J. Mooij and H. Kappen,
  arXiv:cs/0504030, which also discusses the earlier condition of S. Tatikonda and M. Jordan,
  UAI 2002.
* The tree of self-avoiding walks that gives exact marginals: D. Weitz, STOC 2006.
* Bounds on the error of belief propagation: A. Ihler, arXiv:1206.5277 (UAI 2007), who compares the
  self-avoiding tree with the tree of all nonbacktracking walks; J. Mooij and H. Kappen,
  arXiv:0801.3797.

The bounds here are simpler than those and are not claimed to be sharper.
-/

open Finset Real
namespace SKEFTHawking.BeliefPropagation.Ising

noncomputable section

/-! ## The scalar message map -/

/-- The derivative of `log cosh` is `tanh`. -/
theorem hasDerivAt_log_cosh (x : ℝ) : HasDerivAt (fun y => log (cosh y)) (tanh x) x := by
  have := (hasDerivAt_cosh x).log (cosh_pos x).ne'
  rwa [← tanh_eq_sinh_div_cosh] at this

/-- `tanh` is monotone. -/
theorem tanh_mono : Monotone tanh := fun x y h => by
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, div_le_div_iff₀ (cosh_pos _) (cosh_pos _)]
  have := sinh_nonneg_iff.2 (sub_nonneg.2 h)
  rw [sinh_sub] at this
  linarith

/-- The difference of two values of `tanh`. -/
theorem tanh_sub_tanh (x y : ℝ) : tanh x - tanh y = sinh (x - y) / (cosh x * cosh y) := by
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, sinh_sub]
  field_simp [(cosh_pos x).ne', (cosh_pos y).ne']

/-- `tanh` is strictly increasing. -/
theorem tanh_lt_tanh_of_lt {x y : ℝ} (h : x < y) : tanh x < tanh y := by
  rw [← sub_pos, tanh_sub_tanh]
  exact div_pos (sinh_pos_iff.2 (sub_pos.2 h)) (mul_pos (cosh_pos _) (cosh_pos _))

/-- Two values of `tanh` are furthest apart when their arguments are opposite. -/
theorem abs_tanh_sub_tanh_half_le (x y : ℝ) : |tanh x - tanh y| / 2 ≤ tanh (|x - y| / 2) := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]; exact this y x (le_of_not_ge h)
  rw [tanh_sub_tanh, abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg (div_nonneg
    (sinh_nonneg_iff.2 (sub_nonneg.2 h)) (mul_pos (cosh_pos _) (cosh_pos _)).le)]
  set d := (x - y) / 2 with hd
  have hd0 : 0 ≤ sinh d := sinh_nonneg_iff.2 (by linarith)
  have e : x - y = 2 * d := by ring
  have h1 : cosh d ^ 2 ≤ cosh x * cosh y := by
    have a := cosh_add x y
    have b := cosh_sub x y
    rw [e, cosh_two_mul] at b
    nlinarith [one_le_cosh (x + y), cosh_sq_sub_sinh_sq d]
  rw [e, sinh_two_mul, tanh_eq_sinh_div_cosh, div_div, div_le_div_iff₀
    (by have := cosh_pos x; have := cosh_pos y; positivity) (cosh_pos _)]
  nlinarith [mul_le_mul_of_nonneg_left h1 hd0]

/-- `tanh` is nonnegative on nonnegative reals. -/
theorem tanh_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ tanh x := by simpa using tanh_mono h

/-- `tanh` is 1-Lipschitz. -/
theorem abs_tanh_sub_tanh_le (x y : ℝ) : |tanh x - tanh y| ≤ |x - y| := by
  have hd (z : ℝ) : HasDerivAt tanh (1 / cosh z ^ 2) z := by
    have h := (hasDerivAt_sinh z).div (hasDerivAt_cosh z) (cosh_pos z).ne'
    have e : (fun z => sinh z / cosh z) = tanh := funext fun z => (tanh_eq_sinh_div_cosh z).symm
    rw [show sinh / cosh = tanh from e] at h
    convert h using 2
    linear_combination -cosh_sq_sub_sinh_sq z
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1) (s := Set.univ)
    (fun z _ => (hd z).hasDerivWithinAt) (fun z _ => by
      rw [norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (one_le_pow₀ (one_le_cosh z)) (by positivity)) convex_univ
    (Set.mem_univ y) (Set.mem_univ x)
  simpa [norm_eq_abs] using this

/-- The message sent across an edge with coupling `a` by a spin with half log-odds `h`. It equals
`artanh (tanh a * tanh h)`. -/
def msg (a h : ℝ) : ℝ := (log (cosh (h + a)) - log (cosh (h - a))) / 2

@[simp] theorem msg_zero (h : ℝ) : msg 0 h = 0 := by simp [msg]

/-- A message is at most the coupling in size. -/
theorem abs_msg_le (a h : ℝ) : |msg a h| ≤ |a| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun y => log (cosh y))
    (f' := tanh) (C := 1) (s := Set.univ) (x := h - a) (y := h + a)
    (fun x _ => (hasDerivAt_log_cosh x).hasDerivWithinAt)
    (fun x _ => by rw [norm_eq_abs]; exact (abs_tanh_lt_one x).le) convex_univ trivial trivial
  rw [norm_eq_abs, norm_eq_abs, show h + a - (h - a) = 2 * a by ring, abs_mul, abs_two] at this
  rw [msg, abs_div, abs_two]; linarith

/-- The slope of the message map, before dividing by two. -/
theorem abs_tanh_sub_le (a h : ℝ) : |tanh (h + a) - tanh (h - a)| ≤ 2 * tanh |a| := by
  have hc := cosh_pos a
  have h1 := cosh_pos (h + a)
  have h2 := cosh_pos (h - a)
  have e1 : tanh (h + a) - tanh (h - a) = 2 * (sinh a * cosh a) / (cosh (h + a) * cosh (h - a)) := by
    rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, div_sub_div _ _ h1.ne' h2.ne']
    congr 1
    rw [sinh_add, sinh_sub, cosh_add, cosh_sub]
    linear_combination (2 * sinh a * cosh a) * cosh_sq_sub_sinh_sq h
  have e2 : cosh a ^ 2 ≤ cosh (h + a) * cosh (h - a) := by
    rw [cosh_add, cosh_sub]
    nlinarith [cosh_sq_sub_sinh_sq h, cosh_sq_sub_sinh_sq a, sq_nonneg (sinh h)]
  have e3 : tanh |a| = |sinh a| / cosh a := by
    rw [tanh_eq_sinh_div_cosh, cosh_abs, abs_sinh]
  rw [e1, e3, abs_div, abs_mul, abs_two, abs_mul, abs_of_pos hc, abs_of_pos (mul_pos h1 h2),
    div_le_iff₀ (mul_pos h1 h2)]
  calc 2 * (|sinh a| * cosh a) = 2 * (|sinh a| / cosh a) * cosh a ^ 2 := by field_simp
    _ ≤ _ := by gcongr

/-- The message map contracts by `tanh |a|`. -/
theorem abs_msg_sub_le (a x y : ℝ) : |msg a x - msg a y| ≤ tanh |a| * |x - y| := by
  have hd : ∀ h ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt (msg a) ((tanh (h + a) - tanh (h - a)) / 2) Set.univ h := fun h _ => by
    have h1 := (hasDerivAt_log_cosh (h + a)).comp_add_const h a
    have h2 := (hasDerivAt_log_cosh (h - a)).comp_sub_const h a
    exact ((h1.sub h2).div_const 2).hasDerivWithinAt
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := tanh |a|) hd (fun h _ => by
    rw [norm_eq_abs, abs_div, abs_two]; linarith [abs_tanh_sub_le a h]) convex_univ
    (Set.mem_univ y) (Set.mem_univ x)
  simpa [norm_eq_abs] using this

/-! ## The model -/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The value `±1` of a spin. -/
def spin (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem spin_true : spin true = 1 := rfl
@[simp] theorem spin_false : spin false = -1 := rfl
theorem spin_sq (b : Bool) : spin b * spin b = 1 := by cases b <;> simp

/-- The Boltzmann weight. Each pair is counted twice and halved; `J` is meant to be symmetric with
zero diagonal. -/
def weight (J : V → V → ℝ) (θ : V → ℝ) (σ : V → Bool) : ℝ :=
  exp ((∑ i, ∑ j, J i j * (spin (σ i) * spin (σ j))) / 2 + ∑ i, θ i * spin (σ i))

/-- The weight of the configurations with spin `b` at `v`. -/
def pinned (J : V → V → ℝ) (θ : V → ℝ) (v : V) (b : Bool) : ℝ :=
  ∑ σ : V → Bool with σ v = b, weight J θ σ

/-- The partition function. -/
def total (J : V → V → ℝ) (θ : V → ℝ) : ℝ := ∑ σ : V → Bool, weight J θ σ

/-- Half the log-odds of spin up at `v`. -/
def logOdds (J : V → V → ℝ) (θ : V → ℝ) (v : V) : ℝ :=
  (log (pinned J θ v true) - log (pinned J θ v false)) / 2

/-- The couplings with all edges at `R` removed. -/
def cut (J : V → V → ℝ) (R : Finset V) (i j : V) : ℝ := if i ∈ R ∨ j ∈ R then 0 else J i j

theorem pinned_pos (J : V → V → ℝ) (θ : V → ℝ) (v : V) (b : Bool) : 0 < pinned J θ v b :=
  sum_pos (fun _ _ => exp_pos _) ⟨fun _ => b, by simp⟩

theorem total_eq (J : V → V → ℝ) (θ : V → ℝ) (v : V) :
    total J θ = pinned J θ v true + pinned J θ v false := by
  rw [total, ← sum_filter_add_sum_filter_not univ (fun σ : V → Bool => σ v = true), pinned, pinned]
  simp

theorem total_pos (J : V → V → ℝ) (θ : V → ℝ) : 0 < total J θ :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

/-- Shifting the field at `k` multiplies the weight. -/
theorem weight_update (J : V → V → ℝ) (θ : V → ℝ) (k : V) (a : ℝ) (σ : V → Bool) :
    weight J (Function.update θ k (θ k + a)) σ = exp (a * spin (σ k)) * weight J θ σ := by
  rw [weight, weight, ← exp_add]
  congr 1
  have e : ∑ i, Function.update θ k (θ k + a) i * spin (σ i) =
      a * spin (σ k) + ∑ i, θ i * spin (σ i) := by
    rw [← add_sum_erase univ (fun i => Function.update θ k (θ k + a) i * spin (σ i)) (mem_univ k),
      ← add_sum_erase univ (fun i => θ i * spin (σ i)) (mem_univ k),
      sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]]
    simp only [Function.update_self]
    ring
  rw [e]; ring

/-- The partition function after a shift of one field. -/
theorem total_update (J : V → V → ℝ) (θ : V → ℝ) (k : V) (a : ℝ) :
    total J (Function.update θ k (θ k + a)) =
      exp a * pinned J θ k true + exp (-a) * pinned J θ k false := by
  rw [total_eq _ _ k, pinned, pinned, pinned, pinned, mul_sum, mul_sum]
  congr 1 <;> refine sum_congr rfl fun σ hσ => ?_ <;>
    rw [weight_update, (mem_filter.1 hσ).2] <;> simp

/-- The two-state sum behind the message map. -/
theorem log_two_state {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (a : ℝ) :
    log (exp a * p + exp (-a) * q) - log (exp (-a) * p + exp a * q) =
      2 * msg a ((log p - log q) / 2) := by
  set h := (log p - log q) / 2 with hh
  set c := exp ((log p + log q) / 2)
  have ep : p = c * exp h := by
    rw [← exp_add, hh]
    conv_lhs => rw [← exp_log hp]
    congr 1; ring
  have eq : q = c * exp (-h) := by
    rw [← exp_add, hh]
    conv_lhs => rw [← exp_log hq]
    congr 1; ring
  have key (b : ℝ) : exp b * p + exp (-b) * q = 2 * c * cosh (h + b) := by
    rw [ep, eq, cosh_eq, neg_add, exp_add, exp_add]; ring
  have hc : 0 < 2 * c := by positivity
  have key' := key (-a)
  rw [neg_neg] at key'
  rw [key, key', log_mul hc.ne' (cosh_pos _).ne', log_mul hc.ne' (cosh_pos _).ne', msg,
    ← sub_eq_add_neg h]
  ring

/-- Flipping the field at one vertex changes the partition function by one message. -/
theorem log_total_update_sub (J : V → V → ℝ) (θ : V → ℝ) (k : V) (a : ℝ) :
    log (total J (Function.update θ k (θ k + a))) - log (total J (Function.update θ k (θ k - a))) =
      2 * msg a (logOdds J θ k) := by
  have := log_two_state (pinned_pos J θ k true) (pinned_pos J θ k false) a
  rwa [sub_eq_add_neg (θ k), total_update, total_update, neg_neg]

/-- Flipping the shifts one vertex at a time gives a sum of messages, each in a model whose fields
differ from `θ` by at most the shift. -/
theorem exists_fields (K : V → V → ℝ) (θ a : V → ℝ) (S : Finset V) :
    ∃ ϑ : V → V → ℝ, (∀ k, ϑ k k = θ k) ∧ (∀ k i, |ϑ k i - θ i| ≤ |a i|) ∧
      log (total K fun i => if i ∈ S then θ i + a i else θ i - a i) - log (total K (θ - a)) =
        2 * ∑ k ∈ S, msg (a k) (logOdds K (ϑ k) k) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => θ, by simp, by simp, by
      simp only [notMem_empty, ite_false, sum_empty, mul_zero]; exact sub_self _⟩
  | insert k S hk ih =>
    obtain ⟨ϑ, h1, h2, h3⟩ := ih
    set φ : V → ℝ := fun i => if i = k then θ k else if i ∈ S then θ i + a i else θ i - a i with hφ
    have hφk : φ k = θ k := by simp [hφ]
    refine ⟨Function.update ϑ k φ, fun j => ?_, fun j i => ?_, ?_⟩
    · by_cases hj : j = k
      · subst hj; simp [hφk]
      · rw [Function.update_of_ne hj, h1]
    · by_cases hj : j = k
      · subst hj
        rw [Function.update_self, hφ]
        dsimp only
        split_ifs with h h'
        · subst h; simp
        · simp
        · simp
      · rw [Function.update_of_ne hj]; exact h2 j i
    · have e1 : (fun i => if i ∈ insert k S then θ i + a i else θ i - a i) =
          Function.update φ k (φ k + a k) := by
        ext i
        by_cases hi : i = k
        · subst hi; simp [hφk]
        · simp [hi, hφ]
      have e2 : (fun i => if i ∈ S then θ i + a i else θ i - a i) =
          Function.update φ k (φ k - a k) := by
        ext i
        by_cases hi : i = k
        · subst hi; simp [hφk, hk]
        · simp [hi, hφ]
      have h4 := log_total_update_sub K φ k (a k)
      rw [← e1, ← e2] at h4
      rw [sum_insert hk, Function.update_self, sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hk)]]
      linarith

/-- Fixing the spin at `v` removes `v` and shifts its neighbours' fields by the coupling. -/
theorem weight_pin {J : V → V → ℝ} (hs : ∀ i j, J i j = J j i) {v : V} (hv : J v v = 0)
    (θ : V → ℝ) (σ : V → Bool) :
    weight J θ σ = weight (cut J {v}) (θ + spin (σ v) • J v) σ := by
  rw [weight, weight]
  congr 1
  have e (i j : V) : J i j * (spin (σ i) * spin (σ j)) =
      cut J {v} i j * (spin (σ i) * spin (σ j)) +
        ((if i = v then J v j * (spin (σ v) * spin (σ j)) else 0) +
          if j = v then J v i * (spin (σ v) * spin (σ i)) else 0) := by
    unfold cut
    by_cases hi : i = v <;> by_cases hj : j = v
    · subst hi; subst hj; simp [hv]
    · subst hi; simp [hj]
    · subst hj; simp [hi, hs i j, mul_comm (spin (σ i))]
    · simp [hi, hj]
  rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => e i j]
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun i j => if i = v then J v j * (spin (σ v) * spin (σ j)) else 0)]
  simp only [sum_ite_eq', mem_univ, ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    sum_add_distrib]
  rw [sum_congr rfl fun i _ => show spin (σ v) * J v i * spin (σ i) =
    J v i * (spin (σ v) * spin (σ i)) by ring]
  ring

/-- A decoupled spin only sees its own field. -/
theorem weight_flip {J : V → V → ℝ} {v : V} (hv : ∀ i, J v i = 0) (hv' : ∀ i, J i v = 0)
    (θ : V → ℝ) (σ : V → Bool) (h : σ v = false) :
    weight J θ σ = exp (-2 * θ v) * weight J θ (Function.update σ v true) := by
  rw [weight, weight, ← exp_add]
  congr 1
  have e : ∑ i, ∑ j, J i j * (spin (Function.update σ v true i) *
      spin (Function.update σ v true j)) = ∑ i, ∑ j, J i j * (spin (σ i) * spin (σ j)) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      by_cases hi : i = v
      · subst hi; simp [hv]
      · by_cases hj : j = v
        · subst hj; simp [hv']
        · simp [hi, hj]
  have e2 : ∑ i, θ i * spin (σ i) =
      -2 * θ v + ∑ i, θ i * spin (Function.update σ v true i) := by
    rw [← add_sum_erase univ (fun i => θ i * spin (σ i)) (mem_univ v),
      ← add_sum_erase univ (fun i => θ i * spin (Function.update σ v true i)) (mem_univ v),
      sum_congr rfl (s₁ := univ.erase v)
        (f := fun i => θ i * spin (Function.update σ v true i)) fun i hi => by
        rw [Function.update_of_ne (ne_of_mem_erase hi)], h]
    simp only [Function.update_self, spin_true, spin_false]
    ring
  rw [e, e2]; ring

/-- The two pinned sums at a decoupled vertex differ by a factor. -/
theorem pinned_flip {J : V → V → ℝ} {v : V} (hv : ∀ i, J v i = 0) (hv' : ∀ i, J i v = 0)
    (θ : V → ℝ) : pinned J θ v false = exp (-2 * θ v) * pinned J θ v true := by
  rw [pinned, pinned, mul_sum]
  refine sum_bij' (fun σ _ => Function.update σ v true) (fun σ _ => Function.update σ v false)
    (by simp) (by simp) ?_ ?_ fun σ hσ => weight_flip hv hv' θ σ (mem_filter.1 hσ).2
  · intro σ hσ; ext i; by_cases hi : i = v
    · subst hi; simp [(mem_filter.1 hσ).2]
    · simp [hi]
  · intro σ hσ; ext i; by_cases hi : i = v
    · subst hi; simp [(mem_filter.1 hσ).2]
    · simp [hi]

/-- **Exact cavity recursion.** The half log-odds at `v` are its field plus one message per neighbour
`k`, where the message carries the half log-odds of `k` once `v` is removed and the other neighbours'
fields are shifted by at most their coupling to `v`. -/
theorem exists_cavity {J : V → V → ℝ} (hs : ∀ i j, J i j = J j i) {v : V} (hv : J v v = 0)
    (θ : V → ℝ) : ∃ ϑ : V → V → ℝ, (∀ k, ϑ k k = θ k) ∧ (∀ k i, |ϑ k i - θ i| ≤ |J v i|) ∧
      logOdds J θ v = θ v + ∑ k, msg (J v k) (logOdds (cut J {v}) (ϑ k) k) := by
  obtain ⟨ϑ, h1, h2, h3⟩ := exists_fields (cut J {v}) θ (J v) univ
  refine ⟨ϑ, h1, h2, ?_⟩
  have hc (i : V) : cut J {v} v i = 0 := by simp [cut]
  have hc' (i : V) : cut J {v} i v = 0 := by simp [cut]
  have hp (b : Bool) : pinned J θ v b = pinned (cut J {v}) (θ + spin b • J v) v b :=
    sum_congr rfl fun σ hσ => by rw [weight_pin hs hv, (mem_filter.1 hσ).2]
  have hpt := hp true
  have hpf := hp false
  rw [spin_true, one_smul] at hpt
  rw [spin_false, neg_one_smul, ← sub_eq_add_neg] at hpf
  have ht (φ : V → ℝ) (hφ : φ v = θ v) : log (total (cut J {v}) φ) =
      log (pinned (cut J {v}) φ v true) + log (1 + exp (-2 * θ v)) := by
    rw [total_eq _ _ v, pinned_flip hc hc', hφ, ← log_mul (pinned_pos _ _ _ _).ne' (by positivity)]
    congr 1; ring
  simp only [mem_univ, ite_true] at h3
  rw [show (fun i => θ i + J v i) = θ + J v from rfl, ht _ (by simp [hv]), ht _ (by simp [hv])] at h3
  rw [logOdds, hpt, hpf, pinned_flip hc hc' (θ - J v),
    log_mul (exp_pos _).ne' (pinned_pos _ _ _ _).ne', log_exp, Pi.sub_apply, hv]
  linarith

/-! ## Belief propagation -/

/-- The parallel belief-propagation update. The message from `k` towards `p` uses what `k` hears from
every vertex except `p`; it is set to `0` when `k` and `p` are not coupled. -/
def isingStep (J : V → V → ℝ) (θ : V → ℝ) (h : V → V → ℝ) (k p : V) : ℝ :=
  if J k p = 0 then 0 else θ k + ∑ l ∈ univ.erase p, msg (J k l) (h l k)

/-- The half log-odds that belief propagation assigns to `v`. -/
def belief (J : V → V → ℝ) (θ : V → ℝ) (h : V → V → ℝ) (v : V) : ℝ :=
  θ v + ∑ k, msg (J v k) (h k v)

/-- The error weight below `k`, reached from `p` after visiting the vertices of `R`. The first sum is
over the edges that close a cycle. The first argument bounds the number of steps; the number of
unvisited vertices suffices. -/
def walkErr (J : V → V → ℝ) : ℕ → Finset V → V → V → ℝ
  | 0, _, _, _ => 0
  | n + 1, R, k, p => ∑ r ∈ R.erase p, 2 * |J k r| +
      ∑ l ∈ (insert k R)ᶜ, tanh |J k l| * walkErr J n (insert k R) l k

omit [Fintype V] in
/-- Removing one more vertex. -/
theorem cut_cut (J : V → V → ℝ) (R : Finset V) (k : V) :
    cut (cut J R) {k} = cut J (insert k R) := by
  ext i j; simp only [cut, mem_singleton, mem_insert]
  split_ifs <;> first | rfl | (exfalso; tauto)

theorem tanh_abs_nonneg (a : ℝ) : 0 ≤ tanh |a| := tanh_nonneg (abs_nonneg a)

theorem walkErr_nonneg (J : V → V → ℝ) (n : ℕ) (R : Finset V) (k p : V) :
    0 ≤ walkErr J n R k p := by
  induction n generalizing R k p with
  | zero => exact le_rfl
  | succ n ih =>
    rw [walkErr]
    exact add_nonneg (sum_nonneg fun _ _ => by positivity)
      (sum_nonneg fun _ _ => mul_nonneg (tanh_abs_nonneg _) (ih _ _ _))

/-- **Cavity comparison.** After removing the visited set `R`, the exact half log-odds of `k` and the
fixed-point message from `k` towards `p` differ by at most `walkErr`. -/
theorem abs_logOdds_cut_sub_le {J : V → V → ℝ} (hs : ∀ i j, J i j = J j i) (hd : ∀ i, J i i = 0)
    {θ : V → ℝ} {h : V → V → ℝ} (hfix : isingStep J θ h = h) (n : ℕ) :
    ∀ (R : Finset V) (k p : V) (φ : V → ℝ), p ∈ R → k ∉ R → Rᶜ.card ≤ n → J k p ≠ 0 →
      (∀ i, |φ i - θ i| ≤ ∑ r ∈ R, |J i r|) → |φ k - θ k| ≤ ∑ r ∈ R.erase p, |J k r| →
      |logOdds (cut J R) φ k - h k p| ≤ walkErr J n R k p := by
  induction n with
  | zero =>
    intro R k p φ _ hk hn
    exact absurd (card_pos.2 ⟨k, mem_compl.2 hk⟩) (by omega)
  | succ n ih =>
    intro R k p φ hp hk hn hkp hφ hφk
    obtain ⟨ϑ, h1, h2, h3⟩ := exists_cavity (J := cut J R)
      (fun i j => by simp only [cut, or_comm, hs i j]) (v := k) (by simp [cut, hd]) φ
    rw [h3, cut_cut, ← hfix, isingStep, ite_eq_right hkp]
    set g := fun l => logOdds (cut J (insert k R)) (ϑ l) l
    have hpk : p ≠ k := fun e => hk (e ▸ hp)
    -- split the two sums over `R` and its complement
    have s1 : ∑ l, msg (cut J R k l) (g l) = ∑ l ∈ (insert k R)ᶜ, msg (J k l) (g l) := by
      rw [← sum_add_sum_compl (insert k R), sum_eq_zero, zero_add]
      · refine sum_congr rfl fun l hl => ?_
        rw [mem_compl, mem_insert, not_or] at hl
        rw [cut, ite_eq_right (by tauto)]
      · intro l hl
        rcases mem_insert.1 hl with e | hl
        · subst e; simp [cut, hd]
        · simp [cut, hl]
    have s2 : ∑ l ∈ univ.erase p, msg (J k l) (h l k) =
        ∑ r ∈ R.erase p, msg (J k r) (h r k) + ∑ l ∈ (insert k R)ᶜ, msg (J k l) (h l k) := by
      have hsub : (insert k R)ᶜ ⊆ univ.erase p := fun l hl => by
        rw [mem_compl, mem_insert, not_or] at hl
        exact mem_erase.2 ⟨fun e => hl.2 (e ▸ hp), mem_univ _⟩
      rw [← sum_sdiff hsub, show univ.erase p \ (insert k R)ᶜ = insert k (R.erase p) by
        ext l; simp only [mem_sdiff, mem_erase, mem_univ, mem_compl, mem_insert]
        by_cases hl : l = k
        · subst hl; simp [Ne.symm hpk]
        · tauto, sum_insert (fun hh => hk (mem_of_mem_erase hh)), hd, msg_zero, zero_add]
    rw [s1, s2, walkErr]
    have b1 : |∑ r ∈ R.erase p, msg (J k r) (h r k)| ≤ ∑ r ∈ R.erase p, |J k r| :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_msg_le _ _)
    have b2 : |∑ l ∈ (insert k R)ᶜ, (msg (J k l) (g l) - msg (J k l) (h l k))| ≤
        ∑ l ∈ (insert k R)ᶜ, tanh |J k l| * walkErr J n (insert k R) l k := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l hl => ?_)
      rw [mem_compl] at hl
      by_cases h0 : J k l = 0
      · simp [h0]
      refine (abs_msg_sub_le _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (tanh_abs_nonneg _))
      have hstep (i : V) : |ϑ l i - φ i| ≤ |J i k| := (h2 l i).trans (by
        rw [cut]; split_ifs
        · simp
        · rw [hs])
      refine ih (insert k R) l k (ϑ l) (mem_insert_self _ _) hl ?_ (by rwa [hs]) (fun i => ?_) ?_
      · have := card_lt_card (compl_ssubset_compl.2 (ssubset_insert hk)); omega
      · rw [sum_insert hk]
        calc |ϑ l i - θ i| = |(ϑ l i - φ i) + (φ i - θ i)| := by ring_nf
          _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hstep i) (hφ i))
      · rw [h1, erase_insert hk]; exact hφ l
    rw [sum_sub_distrib] at b2
    have e : φ k + ∑ l ∈ (insert k R)ᶜ, msg (J k l) (g l) -
        (θ k + (∑ r ∈ R.erase p, msg (J k r) (h r k) +
          ∑ l ∈ (insert k R)ᶜ, msg (J k l) (h l k))) =
        ((φ k - θ k) - ∑ r ∈ R.erase p, msg (J k r) (h r k)) +
          (∑ l ∈ (insert k R)ᶜ, msg (J k l) (g l) -
            ∑ l ∈ (insert k R)ᶜ, msg (J k l) (h l k)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) b2)
    rw [← mul_sum]; linarith

/-- **Error of a fixed point**, for every graph and every coupling. -/
theorem abs_logOdds_sub_belief_le {J : V → V → ℝ} (hs : ∀ i j, J i j = J j i)
    (hd : ∀ i, J i i = 0) {θ : V → ℝ} {h : V → V → ℝ} (hfix : isingStep J θ h = h) (v : V) :
    |logOdds J θ v - belief J θ h v| ≤
      ∑ k, tanh |J v k| * walkErr J (Fintype.card V) {v} k v := by
  obtain ⟨ϑ, h1, h2, h3⟩ := exists_cavity hs (hd v) θ
  rw [h3, belief, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  by_cases h0 : J v k = 0
  · simp [h0]
  have hkv : k ≠ v := fun e => h0 (e ▸ hd v)
  refine (abs_msg_sub_le _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (tanh_abs_nonneg _))
  exact abs_logOdds_cut_sub_le hs hd hfix _ {v} k v (ϑ k) (mem_singleton_self _)
    (by simpa using hkv) (card_le_univ _) (by rwa [hs])
    (fun i => by rw [sum_singleton, hs i]; exact h2 k i) (by rw [h1]; simp)

/-! ## Graphs without short cycles -/

/-- Every walk from `v` that is a path up to its last step, where it returns to a visited vertex
other than the previous one, has at least `g` edges. The path is written from its end `k` back to
`v`. -/
def ClosesAfter (G : SimpleGraph V) (v : V) (g : ℕ) : Prop :=
  ∀ (k : V) (q : G.Walk k v), q.IsPath → ∀ r ∈ q.support, r ≠ q.snd → G.Adj k r → g ≤ q.length + 1

omit [Fintype V] in
/-- Closing a path at a visited vertex other than the previous one gives a cycle. -/
theorem isCycle_of_closes {G : SimpleGraph V} {k v : V} {q : G.Walk k v} (hq : q.IsPath) {r : V}
    (hr : r ∈ q.support) (hrs : r ≠ q.snd) (hkr : G.Adj k r) :
    (SimpleGraph.Walk.cons hkr.symm (q.takeUntil r hr)).IsCycle := by
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  refine ⟨hq.takeUntil hr, fun he => hrs ?_⟩
  cases q with
  | nil => simp at hr; subst hr; exact absurd hkr G.irrefl
  | @cons _ w _ hkw q =>
    have hrk : r ≠ k := hkr.ne'
    rw [SimpleGraph.Walk.takeUntil_cons (by simpa [hrk] using hr) (Ne.symm hrk),
      SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with he | he
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact absurd h1 hrk
      · simpa using h1
    · have := SimpleGraph.Walk.snd_mem_support_of_mem_edges _ he
      exact absurd (SimpleGraph.Walk.support_takeUntil_subset_support _ _ this)
        ((SimpleGraph.Walk.cons_isPath_iff _ _).1 hq).2

omit [Fintype V] in
/-- The girth bounds the length of a first closing walk. -/
theorem closesAfter_of_le_egirth {G : SimpleGraph V} {g : ℕ} (h : (g : ℕ∞) ≤ G.egirth) (v : V) :
    ClosesAfter G v g := by
  intro k q hq r hr hrs hkr
  have hc := isCycle_of_closes hq hr hrs hkr
  have h1 := h.trans hc.egirth_le_length
  rw [SimpleGraph.Walk.length_cons] at h1
  have h2 := q.length_takeUntil_le_length hr
  have h3 : g ≤ (q.takeUntil r hr).length + 1 := by exact_mod_cast h1
  omega

omit [Fintype V] in
/-- A cycle has at least three edges, so `g = 3` is always allowed. -/
theorem closesAfter_three (G : SimpleGraph V) (v : V) : ClosesAfter G v 3 :=
  closesAfter_of_le_egirth G.three_le_egirth v

omit [Fintype V] in
/-- If the ball of radius `r` around `v` contains no cycle, no walk closes before step `r + 3`. The
triangle, with `r = 0`, shows that `r + 3` cannot be raised. -/
theorem closesAfter_of_isAcyclic_ball {G : SimpleGraph V} {v : V} {r : ℕ}
    (h : (G.induce {w | ∃ q : G.Walk w v, q.length ≤ r}).IsAcyclic) : ClosesAfter G v (r + 3) := by
  intro k q hq x hx hxs hkx
  by_contra hlt
  have hc := isCycle_of_closes hq hx hxs hkx
  have h3 := hc.three_le_length
  rw [SimpleGraph.Walk.length_cons] at h3
  have hadd (y : V) (hy : y ∈ q.support) :
      (q.takeUntil y hy).length + (q.dropUntil y hy).length = q.length := by
    rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec]
  have hsub : ∀ y ∈ q.support, y ∈ {w | ∃ q : G.Walk w v, q.length ≤ r} := fun y hy => by
    by_cases e : y = k
    · subst e
      exact ⟨.cons hkx (q.dropUntil x hx), by
        rw [SimpleGraph.Walk.length_cons]; have := hadd x hx; omega⟩
    · refine ⟨q.dropUntil y hy, ?_⟩
      have := hadd y hy
      have h0 : (q.takeUntil y hy).length ≠ 0 := fun h0 =>
        e (SimpleGraph.Walk.eq_of_length_eq_zero h0).symm
      omega
  have hsup : ∀ y ∈ (SimpleGraph.Walk.cons hkx.symm (q.takeUntil x hx)).support,
      y ∈ {w | ∃ q : G.Walk w v, q.length ≤ r} := fun y hy => by
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hy
    rcases hy with e | hy
    · exact e ▸ hsub x hx
    · exact hsub y (SimpleGraph.Walk.support_takeUntil_subset_support _ _ hy)
  refine h ((SimpleGraph.Walk.cons hkx.symm (q.takeUntil x hx)).induce _ hsup) ?_
  have : ((SimpleGraph.Walk.cons hkx.symm (q.takeUntil x hx)).induce _ hsup).map
      (SimpleGraph.Embedding.induce _).toHom = _ := SimpleGraph.Walk.map_induce _ hsup
  rw [← SimpleGraph.Walk.isCycle_map_iff_of_injective
    (f := (SimpleGraph.Embedding.induce _).toHom) Subtype.val_injective, this]
  exact hc

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The walk sum below a path of length `q.length` that ends at `v`. -/
theorem walkErr_le {J : V → V → ℝ} (hJ : ∀ i j, J i j ≠ 0 → G.Adj i j) {b : ℝ}
    (hb : ∀ i j, |J i j| ≤ b) {D : ℕ} (hD : ∀ i, G.degree i ≤ D + 1) (hα : D * tanh b ≤ 1)
    {v : V} {g : ℕ} (hg : ClosesAfter G v g) (n : ℕ) :
    ∀ (k p : V) (q : G.Walk k v) (R : Finset V), q.IsPath → q.snd = p → G.Adj k p →
      insert k R = q.support.toFinset → k ∉ R →
      walkErr J n R k p ≤ 2 * b * D * (D * tanh b) ^ (g - 1 - q.length) := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb v v)
  have ht0 : 0 ≤ tanh b := tanh_nonneg hb0
  have ht (i j : V) : tanh |J i j| ≤ tanh b := tanh_mono (hb i j)
  induction n with
  | zero => intros; exact by rw [walkErr]; positivity
  | succ n ih =>
    intro k p q R hq hqp hkp hR hkR
    have hz {i j : V} (h : ¬ G.Adj i j) : J i j = 0 := by
      by_contra h0; exact h (hJ i j h0)
    set B := 2 * b * D
    set α := D * tanh b
    have hα0 : 0 ≤ α := by positivity
    have hB0 : 0 ≤ B := by positivity
    -- the neighbours other than `p`, split by membership in `R`
    set N := (G.neighborFinset k).erase p
    have hN : N.card ≤ D := by
      rw [card_erase_of_mem ((G.mem_neighborFinset k p).2 hkp), G.card_neighborFinset_eq_degree]
      have := hD k; omega
    have hpR : p ∈ R := by
      have : p ∈ insert k R := by rw [hR, List.mem_toFinset, ← hqp]; exact q.getVert_mem_support 1
      exact (mem_insert.1 this).resolve_left hkp.ne'
    have c1 : ∑ r ∈ R.erase p, 2 * |J k r| = ∑ r ∈ N with r ∈ R, 2 * |J k r| := by
      symm
      refine sum_subset (fun r hr => ?_) fun r hr hr' => ?_
      · rw [mem_filter] at hr; exact mem_erase.2 ⟨(mem_erase.1 hr.1).1, hr.2⟩
      · rw [hz, abs_zero, mul_zero]
        intro ha
        exact hr' (mem_filter.2 ⟨mem_erase.2 ⟨(mem_erase.1 hr).1, by simpa using ha⟩,
          (mem_erase.1 hr).2⟩)
    have c2 : ∑ l ∈ (insert k R)ᶜ, tanh |J k l| * walkErr J n (insert k R) l k =
        ∑ l ∈ N with l ∉ R, tanh |J k l| * walkErr J n (insert k R) l k := by
      symm
      refine sum_subset (fun r hr => ?_) fun r hr hr' => ?_
      · rw [mem_filter] at hr
        rw [mem_compl, mem_insert, not_or]
        exact ⟨((G.mem_neighborFinset k r).1 (mem_erase.1 hr.1).2).ne', hr.2⟩
      · rw [mem_compl, mem_insert, not_or] at hr
        rw [hz, abs_zero, tanh_zero, zero_mul]
        intro ha
        exact hr' (mem_filter.2 ⟨mem_erase.2 ⟨fun e => hr.2 (e ▸ hpR), by simpa using ha⟩, hr.2⟩)
    rw [walkErr, c1, c2]
    have hrec : ∀ l ∈ N.filter (· ∉ R), walkErr J n (insert k R) l k ≤
        B * α ^ (g - 1 - (q.length + 1)) := by
      intro l hl
      rw [mem_filter, mem_erase, G.mem_neighborFinset] at hl
      have hlk := hl.1.2.symm
      have hlR : l ∉ insert k R := by rw [mem_insert, not_or]; exact ⟨hlk.ne, hl.2⟩
      have := ih l k (.cons hlk q) (insert k R)
        ((SimpleGraph.Walk.cons_isPath_iff _ _).2 ⟨hq, by rwa [← List.mem_toFinset, ← hR]⟩)
        (by simp) hlk (by rw [hR]; simp) hlR
      simpa using this
    have hcard : ((N.filter (· ∈ R)).card : ℝ) + (N.filter (· ∉ R)).card ≤ D := by
      rw [← Nat.cast_add, card_filter_add_card_filter_not]; exact_mod_cast hN
    have hE0 : 0 ≤ B * α ^ (g - 1 - (q.length + 1)) := by positivity
    have t2 : ∑ l ∈ N with l ∉ R, tanh |J k l| * walkErr J n (insert k R) l k ≤
        (N.filter (· ∉ R)).card * (tanh b * (B * α ^ (g - 1 - (q.length + 1)))) := by
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun l hl =>
        mul_le_mul (ht k l) (hrec l hl) (walkErr_nonneg _ _ _ _ _) ht0
    rcases lt_or_ge (q.length + 1) g with hlt | hge
    · -- no cycle can close yet
      have hempty : N.filter (· ∈ R) = ∅ := filter_eq_empty_iff.2 fun r hr hrR => by
        rw [mem_erase, G.mem_neighborFinset] at hr
        refine absurd (hg k q hq r ?_ (hqp ▸ hr.1) hr.2) (by omega)
        rw [← List.mem_toFinset, ← hR]; exact mem_insert_of_mem hrR
      rw [hempty, sum_empty, zero_add]
      rw [hempty, card_empty, Nat.cast_zero, zero_add] at hcard
      calc _ ≤ _ := t2
        _ ≤ D * (tanh b * (B * α ^ (g - 1 - (q.length + 1)))) := by gcongr
        _ = B * α ^ (g - 1 - (q.length + 1) + 1) := by rw [pow_succ]; ring
        _ = _ := by congr 2; omega
    · have e0 : g - 1 - q.length = 0 := by omega
      have e1 : g - 1 - (q.length + 1) = 0 := by omega
      rw [e1, pow_zero, mul_one] at t2
      rw [e0, pow_zero, mul_one]
      have t1 : ∑ r ∈ N with r ∈ R, 2 * |J k r| ≤ (N.filter (· ∈ R)).card * (2 * b) := by
        rw [← nsmul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun r _ => by linarith [hb k r]
      have t3 : tanh b * B ≤ 2 * b := by
        calc tanh b * B = 2 * b * α := by ring
          _ ≤ 2 * b * 1 := by gcongr
          _ = _ := mul_one _
      calc _ ≤ (N.filter (· ∈ R)).card * (2 * b) + (N.filter (· ∉ R)).card * (tanh b * B) :=
            add_le_add t1 t2
        _ ≤ (N.filter (· ∈ R)).card * (2 * b) + (N.filter (· ∉ R)).card * (2 * b) := by gcongr
        _ = ((N.filter (· ∈ R)).card + (N.filter (· ∉ R)).card) * (2 * b) := by ring
        _ ≤ D * (2 * b) := by gcongr
        _ = B := by ring

/-- **Certified error of a fixed point** in half log-odds. -/
theorem abs_logOdds_sub_belief_le_pow {J : V → V → ℝ} (hs : ∀ i j, J i j = J j i)
    (hJ : ∀ i j, J i j ≠ 0 → G.Adj i j) {b : ℝ} (hb : ∀ i j, |J i j| ≤ b) {D : ℕ}
    (hD : ∀ i, G.degree i ≤ D + 1) (hα : D * tanh b ≤ 1) {θ : V → ℝ} {h : V → V → ℝ}
    (hfix : isingStep J θ h = h) {v : V} {g : ℕ} (hg2 : 2 ≤ g) (hg : ClosesAfter G v g) :
    |logOdds J θ v - belief J θ h v| ≤ 2 * b * (D + 1) * (D * tanh b) ^ (g - 1) := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb v v)
  have ht0 : 0 ≤ tanh b := tanh_nonneg hb0
  have hd (i : V) : J i i = 0 := by by_contra h0; exact G.irrefl (hJ i i h0)
  refine (abs_logOdds_sub_belief_le hs hd hfix v).trans ?_
  have e : ∑ k, tanh |J v k| * walkErr J (Fintype.card V) {v} k v =
      ∑ k ∈ G.neighborFinset v, tanh |J v k| * walkErr J (Fintype.card V) {v} k v := by
    symm
    refine sum_subset (subset_univ _) fun k _ hk => ?_
    have : J v k = 0 := by by_contra h0; exact hk (by simpa using hJ v k h0)
    simp [this]
  rw [e]
  calc _ ≤ (G.neighborFinset v).card • (tanh b * (2 * b * D * (D * tanh b) ^ (g - 1 - 1))) := by
        refine sum_le_card_nsmul _ _ _ fun k hk => ?_
        rw [G.mem_neighborFinset] at hk
        have := walkErr_le hJ hb hD hα hg (Fintype.card V) k v (.cons hk.symm .nil) {v}
          (by simp [hk.ne']) (by simp) hk.symm (by simp) (by simpa using hk.ne')
        exact mul_le_mul (tanh_mono (hb v k)) (by simpa using this)
          (walkErr_nonneg _ _ _ _ _) ht0
    _ ≤ (D + 1) * (tanh b * (2 * b * D * (D * tanh b) ^ (g - 1 - 1))) := by
        rw [nsmul_eq_mul, G.card_neighborFinset_eq_degree]
        have : (G.degree v : ℝ) ≤ D + 1 := by exact_mod_cast hD v
        gcongr
    _ = 2 * b * (D + 1) * (D * tanh b) ^ (g - 1 - 1 + 1) := by rw [pow_succ]; ring
    _ = _ := by congr 2; omega

/-! ## Convergence -/

/-- One parallel update contracts the largest message difference. -/
theorem abs_isingStep_sub_le {J : V → V → ℝ} {θ : V → ℝ} {α : ℝ} (hα0 : 0 ≤ α)
    (hα : ∀ k p, J k p ≠ 0 → ∑ l ∈ univ.erase p, tanh |J k l| ≤ α) (h h' : V → V → ℝ) (k p : V) :
    |isingStep J θ h k p - isingStep J θ h' k p| ≤ α * dist h h' := by
  unfold isingStep
  split_ifs with h0
  · simpa using mul_nonneg hα0 dist_nonneg
  rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
  calc _ ≤ ∑ l ∈ univ.erase p, |msg (J k l) (h l k) - msg (J k l) (h' l k)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ univ.erase p, tanh |J k l| * dist h h' := sum_le_sum fun l _ =>
        (abs_msg_sub_le _ _ _).trans (mul_le_mul_of_nonneg_left
          (((dist_le_pi_dist (h l) (h' l) k)).trans (dist_le_pi_dist h h' l)) (tanh_abs_nonneg _))
    _ ≤ α * dist h h' := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hα k p h0) dist_nonneg

/-- The update is a contraction. -/
theorem contracting_isingStep {J : V → V → ℝ} (θ : V → ℝ) {α : NNReal} (hα1 : α < 1)
    (hα : ∀ k p, J k p ≠ 0 → ∑ l ∈ univ.erase p, tanh |J k l| ≤ α) :
    ContractingWith α (isingStep J θ) :=
  ⟨hα1, LipschitzWith.of_dist_le_mul fun h h' =>
    (dist_pi_le_iff (by positivity)).2 fun k => (dist_pi_le_iff (by positivity)).2 fun p =>
      abs_isingStep_sub_le α.2 hα h h' k p⟩

/-- **Convergence** from every start to the only fixed point, at a geometric rate. -/
theorem exists_unique_limit {J : V → V → ℝ} (θ : V → ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hα : ∀ k p, J k p ≠ 0 → ∑ l ∈ univ.erase p, tanh |J k l| ≤ α) :
    ∃ h : V → V → ℝ, isingStep J θ h = h ∧ (∀ h', isingStep J θ h' = h' → h' = h) ∧
      ∀ h₀ n, dist ((isingStep J θ)^[n] h₀) h ≤ dist h₀ (isingStep J θ h₀) * α ^ n / (1 - α) := by
  lift α to NNReal using hα0
  have hc := contracting_isingStep θ (by exact_mod_cast hα1) hα
  exact ⟨_, hc.fixedPoint_isFixedPt, fun h' hh => hc.fixedPoint_unique hh,
    fun h₀ n => hc.apriori_dist_iterate_fixedPoint_le h₀ n⟩

omit [DecidableEq V] in
/-- Beliefs depend continuously on the messages. -/
theorem abs_belief_sub_le (J : V → V → ℝ) (θ : V → ℝ) (h h' : V → V → ℝ) (v : V) :
    |belief J θ h v - belief J θ h' v| ≤ (∑ k, tanh |J v k|) * dist h h' := by
  rw [belief, belief, add_sub_add_left_eq_sub, ← sum_sub_distrib, sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ =>
    (abs_msg_sub_le _ _ _).trans (mul_le_mul_of_nonneg_left
      ((dist_le_pi_dist (h k) (h' k) v).trans (dist_le_pi_dist h h' k)) (tanh_abs_nonneg _)))

/-- The probability of spin `b` at `v`. -/
def prob (J : V → V → ℝ) (θ : V → ℝ) (v : V) (b : Bool) : ℝ := pinned J θ v b / total J θ

/-- The probability of spin up in terms of the half log-odds. -/
theorem prob_true (J : V → V → ℝ) (θ : V → ℝ) (v : V) :
    prob J θ v true = (1 + tanh (logOdds J θ v)) / 2 := by
  have hp := pinned_pos J θ v true
  have hq := pinned_pos J θ v false
  set p := pinned J θ v true with hpd
  set q := pinned J θ v false with hqd
  have h1 : exp (logOdds J θ v) * exp (logOdds J θ v) = p / q := by
    rw [← exp_add, logOdds, ← hpd, ← hqd, add_halves, exp_sub, exp_log hp, exp_log hq]
  have h2 := exp_pos (logOdds J θ v)
  rw [prob, total_eq J θ v, ← hpd, ← hqd, tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, exp_neg]
  set e := exp (logOdds J θ v)
  have h3 : e * e * q = p := by rw [h1]; field_simp
  rw [← h3]; field_simp; ring

/-- Both the exact half log-odds and any belief lie within the sum of the couplings at `v` of the
field, whatever the messages are. -/
theorem abs_logOdds_sub_belief_le_trivial {G : SimpleGraph V} [DecidableRel G.Adj]
    {J : V → V → ℝ} (hs : ∀ i j, J i j = J j i) (hJ : ∀ i j, J i j ≠ 0 → G.Adj i j) {b : ℝ}
    (hb : ∀ i j, |J i j| ≤ b) {D : ℕ} (hD : ∀ i, G.degree i ≤ D + 1) (θ : V → ℝ)
    (h : V → V → ℝ) (v : V) : |logOdds J θ v - belief J θ h v| ≤ 2 * b * (D + 1) := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb v v)
  have hd (i : V) : J i i = 0 := by by_contra h0; exact G.irrefl (hJ i i h0)
  obtain ⟨ϑ, -, -, h3⟩ := exists_cavity hs (hd v) θ
  have hsum (f : V → ℝ) : |∑ k, msg (J v k) (f k)| ≤ b * (D + 1) := by
    have e : ∑ k, |J v k| = ∑ k ∈ G.neighborFinset v, |J v k| := by
      symm
      refine sum_subset (subset_univ _) fun k _ hk => ?_
      rw [abs_eq_zero]; by_contra h0; exact hk (by simpa using hJ v k h0)
    calc _ ≤ ∑ k, |J v k| := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_msg_le _ _)
      _ ≤ (G.neighborFinset v).card • b := e ▸ sum_le_card_nsmul _ _ _ fun k _ => hb v k
      _ ≤ _ := by
        rw [nsmul_eq_mul, G.card_neighborFinset_eq_degree, mul_comm]
        have : (G.degree v : ℝ) ≤ D + 1 := by exact_mod_cast hD v
        gcongr
  rw [h3, belief, add_sub_add_left_eq_sub]
  have h1 := abs_le.1 (hsum fun k => logOdds (cut J {v}) (ϑ k) k)
  have h2 := abs_le.1 (hsum fun k => h k v)
  exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

/-- Inside the window the certified bound is strictly below the trivial one. -/
theorem certified_lt_trivial {b α : ℝ} {D g : ℕ} (hb : 0 < b) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hg : 2 ≤ g) : 2 * b * (D + 1) * α ^ (g - 1) < 2 * b * (D + 1) :=
  mul_lt_of_lt_one_right (by positivity) (pow_lt_one₀ hα0 hα1 (by omega))

/-- The same for probabilities: `tanh (b (D + 1))` is the trivial bound there. -/
theorem certified_prob_lt_trivial {b α : ℝ} {D g : ℕ} (hb : 0 < b) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hg : 2 ≤ g) : tanh (b * (D + 1) * α ^ (g - 1)) < tanh (b * (D + 1)) :=
  tanh_lt_tanh_of_lt <|
    mul_lt_of_lt_one_right (by positivity) (pow_lt_one₀ hα0 hα1 (by omega))

/-- **Belief propagation with certified marginals.** Couplings at most `b`, degrees at most `D + 1`,
and `D tanh b < 1`: the parallel update converges from every start to one fixed point, at rate
`(D tanh b) ^ n`, and at every vertex `v` from which no walk closes a cycle before step `g`, the
belief is within `tanh (b (D + 1) (D tanh b) ^ (g - 1))` of the true probability of spin up. -/
theorem belief_propagation_certified {G : SimpleGraph V} [DecidableRel G.Adj] {J : V → V → ℝ}
    (hs : ∀ i j, J i j = J j i) (hJ : ∀ i j, J i j ≠ 0 → G.Adj i j) (θ : V → ℝ) {b : ℝ}
    (hb0 : 0 ≤ b) (hb : ∀ i j, |J i j| ≤ b) {D : ℕ} (hD : ∀ i, G.degree i ≤ D + 1)
    (hα : D * tanh b < 1) :
    ∃ h : V → V → ℝ, (∀ h', isingStep J θ h' = h' ↔ h' = h) ∧
      (∀ h₀ n, dist ((isingStep J θ)^[n] h₀) h ≤
        dist h₀ (isingStep J θ h₀) * (D * tanh b) ^ n / (1 - D * tanh b)) ∧
      ∀ v g, 2 ≤ g → ClosesAfter G v g →
        |prob J θ v true - (1 + tanh (belief J θ h v)) / 2| ≤
          tanh (b * (D + 1) * (D * tanh b) ^ (g - 1)) := by
  have ht0 : 0 ≤ tanh b := tanh_nonneg hb0
  obtain ⟨h, h1, h2, h3⟩ := exists_unique_limit (J := J) θ (α := D * tanh b) (by positivity) hα
    fun k p hkp => by
      have hsub : (G.neighborFinset k).erase p ⊆ univ.erase p := erase_subset_erase _ (subset_univ _)
      rw [← sum_subset hsub fun l hl hl' => by
        have : J k l = 0 := by
          by_contra h0; exact hl' (mem_erase.2 ⟨(mem_erase.1 hl).1, by simpa using hJ k l h0⟩)
        simp [this]]
      refine (sum_le_card_nsmul _ _ (tanh b) fun l _ => tanh_mono (hb k l)).trans ?_
      rw [nsmul_eq_mul, card_erase_of_mem ((G.mem_neighborFinset k p).2 (hJ k p hkp)),
        G.card_neighborFinset_eq_degree]
      gcongr
      have := hD k; omega
  refine ⟨h, fun h' => ⟨h2 h', fun e => e ▸ h1⟩, h3, fun v g hg2 hg => ?_⟩
  have := abs_logOdds_sub_belief_le_pow hs hJ hb hD hα.le h1 hg2 hg
  rw [prob_true, ← sub_div, add_sub_add_left_eq_sub, abs_div, abs_two]
  exact (abs_tanh_sub_tanh_half_le _ _).trans (tanh_mono (by linarith))

/-- The hypotheses hold on the complete graph on four vertices, which has many cycles: for couplings
`1/4` and any fields the certified error is at most `3/16`. -/
theorem complete_four_certified (θ : Fin 4 → ℝ) :
    ∃ h : Fin 4 → Fin 4 → ℝ,
      (∀ h', isingStep (fun i j => if i = j then 0 else 1 / 4) θ h' = h' ↔ h' = h) ∧
      ∀ v, |prob (fun i j => if i = j then 0 else 1 / 4) θ v true -
        (1 + tanh (belief (fun i j => if i = j then 0 else 1 / 4) θ h v)) / 2| ≤ 3 / 16 := by
  have ht := abs_tanh_sub_tanh_le (1 / 4) 0
  have ht0 : 0 ≤ tanh (1 / 4) := tanh_nonneg (by norm_num)
  rw [tanh_zero, sub_zero, sub_zero, abs_of_nonneg ht0, abs_of_nonneg (by norm_num)] at ht
  obtain ⟨h, h1, -, h3⟩ := belief_propagation_certified (G := (⊤ : SimpleGraph (Fin 4)))
    (J := fun i j => if i = j then 0 else 1 / 4) (b := 1 / 4) (D := 2)
    (fun i j => by simp only [eq_comm]) (fun i j => by simp) θ (by norm_num)
    (fun i j => by split_ifs <;> norm_num) (fun i => by simp) (by push_cast; linarith)
  refine ⟨h, h1, fun v => (h3 v 3 (by norm_num) (closesAfter_three _ v)).trans ?_⟩
  have hx : (1 / 4 : ℝ) * ((2 : ℕ) + 1) * ((2 : ℕ) * tanh (1 / 4)) ^ (3 - 1) ≤ 3 / 16 := by
    push_cast; nlinarith
  have := abs_tanh_sub_tanh_le (3 / 16) 0
  rw [tanh_zero, sub_zero, sub_zero] at this
  exact (tanh_mono hx).trans ((le_abs_self _).trans (this.trans (by norm_num [abs_of_pos])))

end
end SKEFTHawking.BeliefPropagation.Ising
