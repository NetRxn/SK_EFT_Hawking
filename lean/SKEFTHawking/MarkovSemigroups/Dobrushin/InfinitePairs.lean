/-
# Infinitely many interacting pairs: a control for Dobrushin's uniqueness theorem

## What is proved

Sites are `ι × Bool` for an arbitrary index set `ι`. The sites `(i, false)` and `(i, true)` form a
pair. Spins are `Bool`, read as `±1` through `spin`. Inside each pair there is an Ising coupling
`K : ℝ` with Boltzmann factor `exp (K s s')`, and different pairs do not interact.

- `pairSpec`: the Gibbs specification, for every finite set of sites.
- `pairSpec_single_site`: the conditional law at one site is
  `exp (K s s') / (2 cosh K)`, where `s'` is the spin of the partner.
- `pairSpec_whole_pair`: if both sites of a pair are resampled, the pair has the law
  `exp (K a b) / (4 cosh K)`.
- `pairSpec_condDist_eq_infinitePi`: under each conditional distribution the pairs are independent.
- `influenceCoeff_pairSpec`: the influence coefficient is `|tanh K|` between partners and `0`
  otherwise. So every row sum is `|tanh K| < 1` (`tsum_influenceCoeff_pairSpec`).
- `isGibbsMeasure_pairMeasure`: the product of the pair laws is a Gibbs measure.
- `isGibbsMeasure_pairSpec_iff`: it is the only one, by `gibbs_unique_of_influence_row_bound`.
- `pairs_control`: the statement for `ℕ × Bool` and `K > 0`, with a positive influence coefficient
  and correlation `tanh K` between partners.

## What is not proved

Each spin interacts only with its partner, and the infinite system is a product of finite ones.
Uniqueness here is also elementary, because the kernel of a union of whole pairs ignores the
boundary. This shows that the hypotheses of the uniqueness theorem can hold on an infinite site set with nonzero
influence. It says nothing about a connected infinite system, for example a lattice Ising model.
`GibbsSpec` does not require compatibility of the kernels of nested regions, and that is not stated
here. No novelty is claimed.

## Method

The conditional distributions are images of independent noise. Each pair gets a fair coin `u` and a
coin `v` that is `true` with probability `exp K / (2 cosh K)`. A spin whose partner is fixed copies
the partner if `v` is `true` and takes the opposite value otherwise.
-/

import Mathlib
import SKEFTHawking.MarkovSemigroups.Dobrushin.UniquenessTheorem

namespace SKEFTHawking.MarkovSemigroups

open MeasureTheory

noncomputable section

namespace InfinitePairs

/-! ## One pair -/

/-- The value `±1` of a spin. -/
def spin (b : Bool) : ℝ := if b then 1 else -1

/-- The probability that two partners have the relative orientation `v`, that is, equal spins for
`v = true` and opposite spins for `v = false`. -/
def agreeProb (K : ℝ) (v : Bool) : ℝ := Real.exp (K * spin v) / (2 * Real.cosh K)

lemma agreeProb_nonneg (K : ℝ) (v : Bool) : 0 ≤ agreeProb K v := by
  have := Real.cosh_pos K
  unfold agreeProb
  positivity

lemma agreeProb_add (K : ℝ) : agreeProb K true + agreeProb K false = 1 := by
  have := (Real.cosh_pos K).ne'
  simp only [agreeProb, spin, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg]
  rw [← add_div, div_eq_one_iff_eq (by positivity), Real.cosh_eq]
  ring

lemma agreeProb_sub (K : ℝ) : agreeProb K true - agreeProb K false = Real.tanh K := by
  have := (Real.cosh_pos K).ne'
  simp only [agreeProb, spin, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg]
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  field_simp

/-- The law of the relative orientation. -/
def agreeLaw (K : ℝ) : Measure Bool :=
  ENNReal.ofReal (agreeProb K true) • Measure.dirac true +
    ENNReal.ofReal (agreeProb K false) • Measure.dirac false

lemma ofReal_agreeProb_add (K : ℝ) :
    ENNReal.ofReal (agreeProb K true) + ENNReal.ofReal (agreeProb K false) = 1 := by
  rw [← ENNReal.ofReal_add (agreeProb_nonneg K _) (agreeProb_nonneg K _), agreeProb_add,
    ENNReal.ofReal_one]

instance agreeLaw.isProbabilityMeasure (K : ℝ) : IsProbabilityMeasure (agreeLaw K) :=
  ⟨by simp [agreeLaw, ofReal_agreeProb_add]⟩

lemma agreeLaw_singleton (K : ℝ) (v : Bool) :
    (agreeLaw K {v}).toReal = agreeProb K v := by
  cases v <;> simp [agreeLaw, agreeProb_nonneg]

/-- The noise attached to one pair: a fair coin and an independent relative orientation. -/
def noiseLaw (K : ℝ) : Measure (Bool × Bool) := fairCoin.prod (agreeLaw K)

instance noiseLaw.isProbabilityMeasure (K : ℝ) : IsProbabilityMeasure (noiseLaw K) := by
  unfold noiseLaw
  infer_instance

/-- The spin with orientation `v` relative to `b`. -/
def follow (b v : Bool) : Bool := if v then b else !b

/-- Resample one pair `s` with noise `n`. The flags `p`, `q` say whether the first and the second
spin are resampled. If only one is, it follows its partner. -/
def pairUpdate (p q : Bool) (s n : Bool × Bool) : Bool × Bool :=
  (if p then (if q then n.1 else follow s.2 n.2) else s.1,
    if q then (if p then follow n.1 n.2 else follow s.1 n.2) else s.2)

lemma measurable_pairOf : Measurable fun n : Bool × Bool => (n.1, follow n.1 n.2) :=
  measurable_of_finite _

lemma measurable_pairUpdate (p q : Bool) :
    Measurable fun z : (Bool × Bool) × (Bool × Bool) => pairUpdate p q z.1 z.2 :=
  measurable_of_finite _

/-- The equilibrium law of one pair, obtained by resampling both spins. -/
def pairLaw (K : ℝ) : Measure (Bool × Bool) :=
  (noiseLaw K).map fun n => (n.1, follow n.1 n.2)

instance pairLaw.isProbabilityMeasure (K : ℝ) : IsProbabilityMeasure (pairLaw K) :=
  Measure.isProbabilityMeasure_map (measurable_of_finite _).aemeasurable

lemma spin_follow (b v : Bool) : spin b * spin (follow b v) = spin v := by
  cases b <;> cases v <;> simp [spin, follow]

lemma noiseLaw_singleton (K : ℝ) (u v : Bool) :
    (noiseLaw K {(u, v)}).toReal = agreeProb K v / 2 := by
  rw [noiseLaw, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
    agreeLaw_singleton]
  cases u <;> simp [fairCoin] <;> ring

/-- **The law of one pair** is `exp (K a b) / (4 cosh K)`. -/
theorem pairLaw_singleton (K : ℝ) (a b : Bool) :
    (pairLaw K {(a, b)}).toReal = Real.exp (K * (spin a * spin b)) / (4 * Real.cosh K) := by
  have h : (fun n : Bool × Bool => (n.1, follow n.1 n.2)) ⁻¹' {(a, b)} = {(a, follow a b)} := by
    ext ⟨u, v⟩
    cases a <;> cases b <;> cases u <;> cases v <;> simp [follow]
  have hs : spin a * spin b = spin (follow a b) := by
    cases a <;> cases b <;> simp [spin, follow]
  rw [pairLaw, Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet, h,
    noiseLaw_singleton, hs, agreeProb]
  ring

/-- The first spin of a pair is a fair coin. -/
lemma pairLaw_fst (K : ℝ) (a : Bool) : (pairLaw K ({a} ×ˢ Set.univ)).toReal = 1 / 2 := by
  rw [pairLaw, Measure.map_apply measurable_pairOf (Set.toFinite _).measurableSet]
  have h : (fun n : Bool × Bool => (n.1, follow n.1 n.2)) ⁻¹' ({a} ×ˢ Set.univ) =
      {a} ×ˢ Set.univ := by
    ext n
    simp
  rw [h, noiseLaw, Measure.prod_prod, measure_univ, mul_one]
  cases a <;> simp [fairCoin]

/-- The second spin of a pair is a fair coin. -/
lemma pairLaw_snd (K : ℝ) (b : Bool) : (pairLaw K (Set.univ ×ˢ {b})).toReal = 1 / 2 := by
  have h : (Set.univ ×ˢ {b} : Set (Bool × Bool)) = {(true, b)} ∪ {(false, b)} := by
    ext ⟨u, v⟩
    cases u <;> simp
  have hd : Disjoint ({(true, b)} : Set (Bool × Bool)) {(false, b)} := by simp
  have hc := (Real.cosh_pos K).ne'
  rw [h, measure_union hd (measurableSet_singleton _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), pairLaw_singleton,
    pairLaw_singleton, ← add_div, div_eq_div_iff (by positivity) (by norm_num), Real.cosh_eq]
  cases b <;> simp [spin] <;> ring

/-- **Resampling preserves the law of one pair,** whichever spins are resampled. -/
theorem map_pairUpdate (K : ℝ) (p q : Bool) :
    ((pairLaw K).prod (noiseLaw K)).map (fun z => pairUpdate p q z.1 z.2) = pairLaw K := by
  have hsingle : ∀ (f : (Bool × Bool) × (Bool × Bool) → Bool × Bool) (_ : Measurable f),
      (∀ a b, (((pairLaw K).prod (noiseLaw K)) (f ⁻¹' {(a, b)})).toReal =
        1 / 2 * agreeProb K (follow a b)) → ((pairLaw K).prod (noiseLaw K)).map f = pairLaw K := by
    intro f hf h
    refine Measure.ext_of_singleton fun ⟨a, b⟩ => ?_
    have := Measure.isProbabilityMeasure_map (μ := (pairLaw K).prod (noiseLaw K)) hf.aemeasurable
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
      Measure.map_apply hf (measurableSet_singleton _), h, pairLaw_singleton, agreeProb]
    have hs : spin a * spin b = spin (follow a b) := by
      cases a <;> cases b <;> simp [spin, follow]
    rw [hs]
    ring
  cases p <;> cases q
  · simp [pairUpdate, Measure.map_fst_prod]
  · refine hsingle _ (measurable_of_finite _) fun a b => ?_
    have h : (fun z : (Bool × Bool) × (Bool × Bool) => pairUpdate false true z.1 z.2) ⁻¹' {(a, b)} =
        ({a} ×ˢ Set.univ) ×ˢ (Set.univ ×ˢ {follow a b}) := by
      ext ⟨⟨u, v⟩, ⟨u', v'⟩⟩
      cases a <;> cases b <;> cases u <;> cases v' <;> simp [pairUpdate, follow]
    rw [h, Measure.prod_prod, ENNReal.toReal_mul, pairLaw_fst, noiseLaw, Measure.prod_prod,
      measure_univ, one_mul, agreeLaw_singleton]
  · refine hsingle _ (measurable_of_finite _) fun a b => ?_
    have h : (fun z : (Bool × Bool) × (Bool × Bool) => pairUpdate true false z.1 z.2) ⁻¹' {(a, b)} =
        (Set.univ ×ˢ {b}) ×ˢ (Set.univ ×ˢ {follow a b}) := by
      ext ⟨⟨u, v⟩, ⟨u', v'⟩⟩
      cases a <;> cases b <;> cases v <;> cases v' <;> simp [pairUpdate, follow]
    rw [h, Measure.prod_prod, ENNReal.toReal_mul, pairLaw_snd, noiseLaw, Measure.prod_prod,
      measure_univ, one_mul, agreeLaw_singleton]
  · have h : (fun z : (Bool × Bool) × (Bool × Bool) => pairUpdate true true z.1 z.2) =
        (fun n : Bool × Bool => (n.1, follow n.1 n.2)) ∘ Prod.snd := by
      funext z
      simp [pairUpdate]
    rw [h, ← Measure.map_map measurable_pairOf measurable_snd, Measure.map_snd_prod, measure_univ,
      one_smul, pairLaw]

/-! ## The specification -/

variable {ι : Type*} [DecidableEq ι]

/-- Read a family of pairs as a spin configuration. -/
def ofPairs (η : ι → Bool × Bool) : SpinConfig (ι × Bool) Bool :=
  fun x => if x.2 then (η x.1).2 else (η x.1).1

/-- The spins of the pair `i`. -/
def toPair (σ : SpinConfig (ι × Bool) Bool) (i : ι) : Bool × Bool := (σ (i, false), σ (i, true))

omit [DecidableEq ι] in
lemma measurable_ofPairs : Measurable (ofPairs (ι := ι)) := by
  refine Measurable.of_eval fun x => ?_
  unfold ofPairs
  split_ifs
  · exact measurable_snd.comp (measurable_pi_apply x.1)
  · exact measurable_fst.comp (measurable_pi_apply x.1)

/-- Resample the spins in `Λ` with the noise `ω`. -/
def resample (Λ : Finset (ι × Bool)) (σ : SpinConfig (ι × Bool) Bool) (ω : ι → Bool × Bool) :
    SpinConfig (ι × Bool) Bool :=
  ofPairs fun i =>
    pairUpdate (decide ((i, false) ∈ Λ)) (decide ((i, true) ∈ Λ)) (toPair σ i) (ω i)

lemma measurable_resample (Λ : Finset (ι × Bool)) :
    Measurable fun z : SpinConfig (ι × Bool) Bool × (ι → Bool × Bool) => resample Λ z.1 z.2 := by
  refine measurable_ofPairs.comp (Measurable.of_eval fun i => ?_)
  have h : Measurable fun z : SpinConfig (ι × Bool) Bool × (ι → Bool × Bool) =>
      (toPair z.1 i, z.2 i) := by
    unfold toPair
    fun_prop
  exact (measurable_pairUpdate _ _).comp h

lemma measurable_resample_right (Λ : Finset (ι × Bool)) (σ : SpinConfig (ι × Bool) Bool) :
    Measurable (resample Λ σ) :=
  (measurable_resample Λ).comp measurable_prodMk_left

lemma resample_of_notMem {Λ : Finset (ι × Bool)} {x : ι × Bool} (hx : x ∉ Λ)
    (σ : SpinConfig (ι × Bool) Bool) (ω : ι → Bool × Bool) : resample Λ σ ω x = σ x := by
  obtain ⟨i, b⟩ := x
  cases b <;> simp [resample, ofPairs, pairUpdate, toPair, hx]

/-- The independent noise of all pairs. -/
def noise (ι : Type*) (K : ℝ) : Measure (ι → Bool × Bool) := Measure.infinitePi fun _ => noiseLaw K

instance noise.isProbabilityMeasure (K : ℝ) : IsProbabilityMeasure (noise ι K) := by
  unfold noise
  infer_instance

/-- **The specification of independent interacting pairs.** The spins in `Λ` are resampled pair by
pair. A spin whose partner lies outside `Λ` is drawn from its conditional law given the partner, and
a pair inside `Λ` is drawn from `pairLaw K`. -/
def pairSpec (ι : Type*) [DecidableEq ι] (K : ℝ) : GibbsSpec (ι × Bool) Bool where
  condDist Λ σ := (noise ι K).map (resample Λ σ)
  isProb Λ σ := Measure.isProbabilityMeasure_map (measurable_resample_right Λ σ).aemeasurable
  consistent Λ σ τ h := by
    congr 1
    funext ω x
    obtain ⟨i, b⟩ := x
    by_cases h0 : (i, false) ∈ Λ <;> by_cases h1 : (i, true) ∈ Λ <;>
      cases b <;> simp [resample, ofPairs, pairUpdate, toPair, h0, h1, h]
  proper Λ σ := by
    have := Measure.isProbabilityMeasure_map (μ := noise ι K)
      (measurable_resample_right Λ σ).aemeasurable
    refine le_antisymm prob_le_one ?_
    refine le_trans (le_of_eq ?_)
      (Measure.le_map_apply (measurable_resample_right Λ σ).aemeasurable _)
    rw [← measure_univ (μ := noise ι K)]
    congr 1
    exact (Set.eq_univ_of_forall fun ω x hx => resample_of_notMem hx σ ω).symm
  measurable_condDist Λ A hA := by
    have h := measurable_measure_prodMk_left (ν := noise ι K) (measurable_resample Λ hA)
    simp only [Measure.map_apply (measurable_resample_right Λ _) hA]
    exact h.ennreal_toReal

variable (K : ℝ)

/-- **The pairs are independent under every conditional distribution.** The pair `i` has the law
obtained by updating the boundary pair with fresh noise. -/
theorem pairSpec_condDist_eq_infinitePi (Λ : Finset (ι × Bool)) (σ : SpinConfig (ι × Bool) Bool) :
    (pairSpec ι K).condDist Λ σ = (Measure.infinitePi fun i => (noiseLaw K).map
      (pairUpdate (decide ((i, false) ∈ Λ)) (decide ((i, true) ∈ Λ)) (toPair σ i))).map
        ofPairs := by
  have hm : ∀ i, Measurable
      (pairUpdate (decide ((i, false) ∈ Λ)) (decide ((i, true) ∈ Λ)) (toPair σ i)) :=
    fun _ => measurable_of_finite _
  have hM : Measurable fun (ω : ι → Bool × Bool) i =>
      pairUpdate (decide ((i, false) ∈ Λ)) (decide ((i, true) ∈ Λ)) (toPair σ i) (ω i) :=
    Measurable.of_eval fun i => (hm i).comp (measurable_pi_apply i)
  rw [← Measure.infinitePi_map_pi _ hm, Measure.map_map measurable_ofPairs hM]
  rfl

/-- The partner of a site. -/
def partner (x : ι × Bool) : ι × Bool := (x.1, !x.2)

omit [DecidableEq ι] in
lemma partner_ne (x : ι × Bool) : partner x ≠ x := by
  obtain ⟨i, b⟩ := x
  cases b <;> simp [partner]

omit [DecidableEq ι] in
lemma noise_eval (i : ι) (B : Set (Bool × Bool)) : noise ι K {ω | ω i ∈ B} = noiseLaw K B := by
  have hB : MeasurableSet B := (Set.toFinite B).measurableSet
  have hi : Measurable fun ω : ι → Bool × Bool => ω i := measurable_pi_apply i
  rw [← Measure.infinitePi_map_eval (fun _ : ι => noiseLaw K) i, Measure.map_apply hi hB]
  rfl

omit [DecidableEq ι] in
lemma measurableSet_spin_eq (x : ι × Bool) (s : Bool) :
    MeasurableSet {τ : SpinConfig (ι × Bool) Bool | τ x = s} := by
  have hx : Measurable fun τ : SpinConfig (ι × Bool) Bool => τ x := measurable_pi_apply x
  exact hx (measurableSet_singleton s)

/-- **The conditional law at one site.** If `x` is resampled and its partner is not, the spin at `x`
is `s` with probability `exp (K s s') / (2 cosh K)`, where `s'` is the partner's spin. -/
theorem condDist_of_partner_notMem {Λ : Finset (ι × Bool)} {x : ι × Bool} (hx : x ∈ Λ)
    (hp : partner x ∉ Λ) (σ : SpinConfig (ι × Bool) Bool) (s : Bool) :
    ((pairSpec ι K).condDist Λ σ {τ | τ x = s}).toReal =
      Real.exp (K * (spin s * spin (σ (partner x)))) / (2 * Real.cosh K) := by
  have hset : resample Λ σ ⁻¹' {τ | τ x = s} =
      {ω | ω x.1 ∈ Set.univ ×ˢ ({follow (σ (partner x)) s} : Set Bool)} := by
    ext ω
    obtain ⟨i, b⟩ := x
    cases b <;> simp only [partner, Bool.not_true, Bool.not_false] at hp ⊢ <;>
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, resample, ofPairs, pairUpdate, toPair, hx, hp,
        follow, Set.mem_prod, Set.mem_univ, true_and, Set.mem_singleton_iff, decide_true,
        decide_false, ite_true, ite_false, Bool.false_eq_true]
    · cases σ (i, true) <;> cases (ω i).2 <;> cases s <;> simp
    · cases σ (i, false) <;> cases (ω i).2 <;> cases s <;> simp
  have hs : spin s * spin (σ (partner x)) = spin (follow (σ (partner x)) s) := by
    cases s <;> cases σ (partner x) <;> simp [spin, follow]
  have hm : MeasurableSet {τ : SpinConfig (ι × Bool) Bool | τ x = s} :=
    measurableSet_spin_eq x s
  change ((noise ι K).map (resample Λ σ) _).toReal = _
  rw [Measure.map_apply (measurable_resample_right Λ σ) hm, hset, noise_eval, noiseLaw,
    Measure.prod_prod, measure_univ, one_mul, agreeLaw_singleton, hs, agreeProb]

/-- The conditional law of `condDist_of_partner_notMem` for the region `{x}`. -/
theorem pairSpec_single_site (x : ι × Bool) (σ : SpinConfig (ι × Bool) Bool) (s : Bool) :
    ((pairSpec ι K).condDist {x} σ {τ | τ x = s}).toReal =
      Real.exp (K * (spin s * spin (σ (partner x)))) / (2 * Real.cosh K) :=
  condDist_of_partner_notMem K (Finset.mem_singleton_self x)
    (by simpa using partner_ne x) σ s

/-- **The conditional law of a whole pair.** If both sites are resampled, the pair has the law
`exp (K a b) / (4 cosh K)`, for every boundary condition. -/
theorem pairSpec_whole_pair {Λ : Finset (ι × Bool)} {i : ι} (h0 : (i, false) ∈ Λ)
    (h1 : (i, true) ∈ Λ) (σ : SpinConfig (ι × Bool) Bool) (a b : Bool) :
    ((pairSpec ι K).condDist Λ σ {τ | τ (i, false) = a ∧ τ (i, true) = b}).toReal =
      Real.exp (K * (spin a * spin b)) / (4 * Real.cosh K) := by
  have hset : resample Λ σ ⁻¹' {τ | τ (i, false) = a ∧ τ (i, true) = b} =
      {ω | ω i ∈ (fun n : Bool × Bool => (n.1, follow n.1 n.2)) ⁻¹' {(a, b)}} := by
    ext ω
    simp [resample, ofPairs, pairUpdate, h0, h1]
  have hm : MeasurableSet {τ : SpinConfig (ι × Bool) Bool | τ (i, false) = a ∧ τ (i, true) = b} :=
    (measurableSet_spin_eq _ a).inter (measurableSet_spin_eq _ b)
  change ((noise ι K).map (resample Λ σ) _).toReal = _
  rw [Measure.map_apply (measurable_resample_right Λ σ) hm, hset, noise_eval,
    ← Measure.map_apply measurable_pairOf (measurableSet_singleton _), ← pairLaw_singleton,
    pairLaw]

/-! ## Influence coefficients -/

/-- On `Bool` the total variation distance is the difference of the probabilities of `true`. -/
lemma tvDist_bool (μ ν : Measure Bool) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDist μ ν = |(μ {true}).toReal - (ν {true}).toReal| := by
  have hc : ∀ (m : Measure Bool) [IsProbabilityMeasure m],
      (m {false}).toReal = 1 - (m {true}).toReal := by
    intro m _
    have h : ({false} : Set Bool) = {true}ᶜ := by ext b; cases b <;> simp
    rw [h]
    exact probReal_compl_eq_one_sub (measurableSet_singleton true)
  refine le_antisymm (csSup_le (tvDist_set_nonempty μ ν) ?_)
    (abs_toReal_sub_le_tvDist μ ν _ (measurableSet_singleton true))
  rintro _ ⟨B, -, rfl⟩
  have hB : B = ∅ ∨ B = {true} ∨ B = {false} ∨ B = Set.univ := by
    by_cases ht : true ∈ B <;> by_cases hf : false ∈ B
    · exact .inr (.inr (.inr (by ext b; cases b <;> simp [ht, hf])))
    · exact .inr (.inl (by ext b; cases b <;> simp [ht, hf]))
    · exact .inr (.inr (.inl (by ext b; cases b <;> simp [ht, hf])))
    · exact .inl (by ext b; cases b <;> simp [ht, hf])
  rcases hB with rfl | rfl | rfl | rfl
  · simp
  · exact le_rfl
  · rw [hc μ, hc ν, sub_sub_sub_cancel_left, abs_sub_comm]
  · rw [measure_univ, measure_univ, sub_self, abs_zero]
    exact abs_nonneg _

lemma marginal_true (x : ι × Bool) (σ : SpinConfig (ι × Bool) Bool) :
    (marginalAtSite ((pairSpec ι K).condDist {x} σ) x {true}).toReal =
      agreeProb K (σ (partner x)) := by
  rw [marginalAtSite_apply _ x (measurableSet_singleton true)]
  refine (pairSpec_single_site K x σ true).trans ?_
  simp [agreeProb, spin]

lemma tvDist_pairSpec (x : ι × Bool) (σ τ : SpinConfig (ι × Bool) Bool) :
    tvDist (marginalAtSite ((pairSpec ι K).condDist {x} σ) x)
        (marginalAtSite ((pairSpec ι K).condDist {x} τ) x) =
      if σ (partner x) = τ (partner x) then 0 else |Real.tanh K| := by
  rw [tvDist_bool, marginal_true, marginal_true, ← agreeProb_sub]
  cases σ (partner x) <;> cases τ (partner x) <;> simp [abs_sub_comm]

/-- **The influence coefficients:** `|tanh K|` between partners and `0` otherwise. -/
theorem influenceCoeff_pairSpec (x y : ι × Bool) :
    influenceCoeff (pairSpec ι K) x y = if y = partner x then |Real.tanh K| else 0 := by
  refine le_antisymm (csSup_le ⟨_, fun _ => true, fun _ => true, fun _ _ => rfl, rfl⟩ ?_) ?_
  · rintro _ ⟨σ, τ, h, rfl⟩
    rw [tvDist_pairSpec]
    by_cases hy : y = partner x
    · rw [ite_eq_left hy]
      split_ifs
      · exact abs_nonneg _
      · exact le_rfl
    · rw [ite_eq_right hy, ite_eq_left (h _ (Ne.symm hy))]
  · split_ifs with hy
    · have h := tvDist_marginalAtSite_le_influenceCoeff (pairSpec ι K) x y (fun _ => true)
        (Function.update (fun _ => true) y false) fun z hz => by simp [hz]
      rw [tvDist_pairSpec] at h
      simpa [hy] using h
    · exact influenceCoeff_nonneg _ x y

/-- Every row of the influence matrix sums to `|tanh K|`. -/
theorem tsum_influenceCoeff_pairSpec (x : ι × Bool) :
    ∑' y, influenceCoeff (pairSpec ι K) x y = |Real.tanh K| := by
  simp only [influenceCoeff_pairSpec, tsum_ite_eq]

lemma finite_support_influenceCoeff (x : ι × Bool) :
    (Function.support (influenceCoeff (pairSpec ι K) x ·)).Finite := by
  refine (Set.finite_singleton (partner x)).subset fun y hy => ?_
  by_contra h
  refine hy ?_
  simp only [influenceCoeff_pairSpec]
  exact ite_eq_right h

/-- The conditional marginal at `x` depends only on the spins in the support of row `x`. For
`K = 0` that support is empty. -/
lemma condDist_eq_of_eqOn_support (x : ι × Bool) (B : Set Bool) (hB : MeasurableSet B)
    (σ τ : SpinConfig (ι × Bool) Bool)
    (h : ∀ y ∈ (finite_support_influenceCoeff K x).toFinset, σ y = τ y) :
    ((pairSpec ι K).condDist {x} σ ((· x) ⁻¹' B)).toReal =
      ((pairSpec ι K).condDist {x} τ ((· x) ⁻¹' B)).toReal := by
  have h0 : tvDist (marginalAtSite ((pairSpec ι K).condDist {x} σ) x)
      (marginalAtSite ((pairSpec ι K).condDist {x} τ) x) = 0 := by
    rw [tvDist_pairSpec]
    split_ifs with hp
    · rfl
    · by_contra hK
      refine hp (h _ ?_)
      simpa [influenceCoeff_pairSpec] using hK
  rw [← marginalAtSite_apply _ x hB, ← marginalAtSite_apply _ x hB, eq_of_tvDist_eq_zero _ _ h0]

/-! ## Existence and uniqueness -/

/-- **The product of the pair laws,** as a measure on spin configurations. -/
def pairMeasure (ι : Type*) (K : ℝ) : Measure (SpinConfig (ι × Bool) Bool) :=
  (Measure.infinitePi fun _ : ι => pairLaw K).map ofPairs

instance pairMeasure.isProbabilityMeasure : IsProbabilityMeasure (pairMeasure ι K) :=
  Measure.isProbabilityMeasure_map measurable_ofPairs.aemeasurable

/-- Resampling the spins in `Λ` preserves the product of the pair laws. -/
lemma map_resample_pairMeasure (Λ : Finset (ι × Bool)) :
    ((pairMeasure ι K).prod (noise ι K)).map (fun z => resample Λ z.1 z.2) = pairMeasure ι K := by
  let g : ι → (Bool × Bool) × (Bool × Bool) → Bool × Bool := fun i z =>
    pairUpdate (decide ((i, false) ∈ Λ)) (decide ((i, true) ∈ Λ)) z.1 z.2
  have hg : ∀ i, Measurable (g i) := fun i => measurable_of_finite _
  have hG : Measurable fun (z : ι → (Bool × Bool) × (Bool × Bool)) i => g i (z i) :=
    Measurable.of_eval fun i => (hg i).comp (measurable_pi_apply i)
  have hzip : Measurable fun (p : (ι → Bool × Bool) × (ι → Bool × Bool)) i => (p.1 i, p.2 i) := by
    fun_prop
  have h1 : (pairMeasure ι K).prod (noise ι K) =
      ((Measure.infinitePi fun _ : ι => pairLaw K).prod (noise ι K)).map
        (Prod.map ofPairs id) := by
    rw [pairMeasure, ← Measure.map_prod_map _ _ measurable_ofPairs measurable_id, Measure.map_id]
  rw [h1, Measure.map_map (measurable_resample Λ) (measurable_ofPairs.prodMap measurable_id)]
  have h2 : (fun z : SpinConfig (ι × Bool) Bool × (ι → Bool × Bool) => resample Λ z.1 z.2) ∘
      Prod.map ofPairs id =
      ofPairs ∘ (fun (z : ι → (Bool × Bool) × (Bool × Bool)) i => g i (z i)) ∘
        fun (p : (ι → Bool × Bool) × (ι → Bool × Bool)) i => (p.1 i, p.2 i) := by
    funext p
    simp [resample, toPair, ofPairs, g]
  rw [h2, ← Measure.map_map measurable_ofPairs (hG.comp hzip), ← Measure.map_map hG hzip, noise,
    Measure.infinitePi_prod_infinitePi, Measure.infinitePi_map_pi _ hg, pairMeasure]
  congr 2
  funext i
  exact map_pairUpdate K _ _

/-- **Existence:** the product of the pair laws is a Gibbs measure for `pairSpec`. -/
theorem isGibbsMeasure_pairMeasure : IsGibbsMeasure (pairSpec ι K) (pairMeasure ι K) where
  dlr Λ A hA := by
    have hS := measurable_resample Λ hA
    have hcond : ∀ σ, (pairSpec ι K).condDist Λ σ A = noise ι K (Prod.mk σ ⁻¹'
        ((fun z : SpinConfig (ι × Bool) Bool × (ι → Bool × Bool) => resample Λ z.1 z.2) ⁻¹' A)) :=
      fun σ => Measure.map_apply (measurable_resample_right Λ σ) hA
    simp only [hcond]
    rw [integral_toReal (measurable_measure_prodMk_left hS).aemeasurable
      (ae_of_all _ fun σ => measure_lt_top _ _), ← Measure.prod_apply hS,
      ← Measure.map_apply (measurable_resample Λ) hA, map_resample_pairMeasure K Λ]

/-- **Existence and uniqueness.** For every index set `ι` and every coupling `K`, a probability
measure is Gibbs for `pairSpec` exactly if it is the product of the pair laws. Uniqueness is
`gibbs_unique_of_influence_row_bound` with `α = |tanh K|`. -/
theorem isGibbsMeasure_pairSpec_iff (μ : Measure (SpinConfig (ι × Bool) Bool))
    [IsProbabilityMeasure μ] : IsGibbsMeasure (pairSpec ι K) μ ↔ μ = pairMeasure ι K := by
  constructor
  · intro h
    exact gibbs_unique_of_influence_row_bound (pairSpec ι K) (abs_nonneg _) (Real.abs_tanh_lt_one K)
      (finite_support_influenceCoeff K) (fun x => (tsum_influenceCoeff_pairSpec K x).le)
      (condDist_eq_of_eqOn_support K) μ _ h (isGibbsMeasure_pairMeasure K)
  · rintro rfl
    exact isGibbsMeasure_pairMeasure K

omit [DecidableEq ι] in
/-- Under the Gibbs measure the pair `i` has the law `pairLaw K`. -/
lemma map_toPair_pairMeasure (i : ι) :
    (pairMeasure ι K).map (fun σ => toPair σ i) = pairLaw K := by
  have hm : Measurable fun σ : SpinConfig (ι × Bool) Bool => toPair σ i := by
    unfold toPair
    fun_prop
  rw [pairMeasure, Measure.map_map hm measurable_ofPairs]
  exact Measure.infinitePi_map_eval (fun _ : ι => pairLaw K) i

omit [DecidableEq ι] in
/-- **The correlation of two partners** under the Gibbs measure is `tanh K`. -/
theorem integral_spin_mul_spin (i : ι) :
    ∫ σ, spin (σ (i, false)) * spin (σ (i, true)) ∂(pairMeasure ι K) = Real.tanh K := by
  have hm : Measurable fun σ : SpinConfig (ι × Bool) Bool => toPair σ i := by
    unfold toPair
    fun_prop
  have h := integral_map (μ := pairMeasure ι K) hm.aemeasurable
    (f := fun z : Bool × Bool => spin z.1 * spin z.2)
    (measurable_of_finite _).aestronglyMeasurable
  rw [map_toPair_pairMeasure] at h
  refine h.symm.trans ?_
  rw [integral_fintype (.of_finite)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, measureReal_def, pairLaw_singleton, spin,
    ite_true, Bool.false_eq_true, ite_false, smul_eq_mul]
  have := (Real.cosh_pos K).ne'
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  field_simp
  ring_nf

/-- **Control on an infinite site set with interaction.** Take pairs indexed by `ℕ` and `K > 0`. All
influence coefficients between partners are `tanh K > 0`, every row sums to `tanh K < 1`, and a
probability measure is Gibbs exactly if it is the product of the pair laws. Under that measure
partners have correlation `tanh K > 0`. So the uniqueness theorem has an instance with infinitely
many interacting sites. -/
theorem pairs_control {K : ℝ} (hK : 0 < K) :
    Infinite (ℕ × Bool) ∧
    (0 < Real.tanh K ∧ Real.tanh K < 1) ∧
    (∀ x : ℕ × Bool, influenceCoeff (pairSpec ℕ K) x (partner x) = Real.tanh K) ∧
    (∀ x : ℕ × Bool, ∑' y, influenceCoeff (pairSpec ℕ K) x y = Real.tanh K) ∧
    (∀ (μ : Measure (SpinConfig (ℕ × Bool) Bool)) [IsProbabilityMeasure μ],
      IsGibbsMeasure (pairSpec ℕ K) μ ↔ μ = pairMeasure ℕ K) ∧
    ∀ n : ℕ, ∫ σ, spin (σ (n, false)) * spin (σ (n, true)) ∂(pairMeasure ℕ K) = Real.tanh K := by
  have ht : 0 < Real.tanh K := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 hK) (Real.cosh_pos K)
  refine ⟨inferInstance, ⟨ht, Real.tanh_lt_one K⟩, fun x => ?_, fun x => ?_,
    fun μ _ => isGibbsMeasure_pairSpec_iff K μ, integral_spin_mul_spin K⟩
  · rw [influenceCoeff_pairSpec, ite_eq_left rfl, abs_of_pos ht]
  · rw [tsum_influenceCoeff_pairSpec, abs_of_pos ht]

end InfinitePairs

end

end SKEFTHawking.MarkovSemigroups
