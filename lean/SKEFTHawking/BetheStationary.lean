import SKEFTHawking.BeliefPropagationCycle

/-!
# The Bethe value is stationary at belief propagation fixed points

For a finite factor graph with positive factors `f a` and positive messages, the Bethe value is

  `log Z_B = ∑ a, log Z_a + ∑ v, log Z_v - ∑ (v, a), log Z_(v, a)`,

where `Z_a` is the total factor belief, `Z_v` the total variable belief and `Z_(v, a)` the sum of
the product of the two messages on an incidence. All beliefs and updates are those of
`BeliefPropagation`.

## Main results

* `log_sum_exp_bounds`: `0 ≤ log ∑ p e^g - ∑ p g ≤ R ^ 2 / 8` for a function with range in an
  interval of length `R` (Jensen's inequality and Hoeffding's lemma).
* `logZB_rescale`: a positive factor on each message does not change `log Z_B`.
* `isScaledFixedPoint_iff_marginals`: a positive bundle is a fixed point up to scale exactly when
  factor, edge and variable beliefs have the same marginals.
* `logZB_sub_bounds`, `abs_logZB_sub_le`: if every message is within a factor `e ^ (± ε)` of a
  fixed point, the Bethe value is off by at most
  `ε ^ 2 / 2 * max (∑ a, d_a ^ 2 + ∑ v, d_v ^ 2) (4 |E|)`. No smallness of `ε` is needed.
* `isScaledFixedPoint_iff_stationary`: the positive fixed points up to scale are exactly the
  positive stationary points of `log Z_B`.
* `logZB_eq_neg_bethe`: the Bethe value is minus the Bethe free energy `betheFreeEnergy` of the
  fixed-point beliefs, that is, minus `∑ a, U_a + ∑ v, (d_v - 1) * H_v` with the entropy
  `H_v = -∑ x, b_v x * log (b_v x)`.
* `bethe_stationary_in_beliefs`: the first variation of the Bethe free energy vanishes at those
  beliefs, among beliefs with matching marginals. The converse in the beliefs is not proved here.
  `triangle_belief_direction` is an instance with a nonzero direction.

## Scope

The results are standard (Yedidia, Freeman and Weiss 2001, 2005; Mézard and Montanari, Information,
Physics, and Computation, 2009); no novelty is claimed. Factors and messages are positive. The
error bound is to the Bethe value at the fixed point, not to the exact `log Z`
(`triangle_bethe_ne_exact`). Evaluate `log Z_B` from the stopped messages: the bound says nothing
about a Bethe free energy computed from stopped beliefs. A stationary point need not be an extremum
(`triangle_saddle`). As in the library, factor beliefs are functions of all variables;
`logZB_eq_local_add` gives the constant that separates them from sums over factor scopes.

The library sums a factor belief over assignments of all variables. For scope-local factors this
adds `∑ a, (n - d_a) * log |X|` to the value with local sums (`logZB_eq_local_add`).
-/

namespace SKEFTHawking.BeliefPropagation.BetheStationary

open Finset Probability

/-! ## One term -/

/-- **Jensen and Hoeffding for a finite sum.** For probability weights `p` and a function with
range in an interval of length `R`, the logarithm of the exponential mean exceeds the mean by at
least `0` and at most `R ^ 2 / 8`. -/
theorem log_sum_exp_bounds {ι : Type*} [Fintype ι] {p g : ι → ℝ} {A R : ℝ}
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (hg : ∀ i, g i ∈ Set.Icc A (A + R)) :
    0 ≤ Real.log (∑ i, p i * Real.exp (g i)) - ∑ i, p i * g i ∧
      Real.log (∑ i, p i * Real.exp (g i)) - ∑ i, p i * g i ≤ R ^ 2 / 8 := by
  have hJ : Real.exp (∑ i, p i * g i) ≤ ∑ i, p i * Real.exp (g i) := by
    simpa using convexOn_exp.map_sum_le (t := univ) (w := p) (p := g) (fun i _ => hp i) h1
      (fun _ _ => Set.mem_univ _)
  have hpos : 0 < ∑ i, p i * Real.exp (g i) := (Real.exp_pos _).trans_le hJ
  refine ⟨sub_nonneg.2 ((Real.le_log_iff_exp_le hpos).2 hJ), ?_⟩
  let : MeasurableSpace ι := ⊤
  let μ : MeasureTheory.Measure ι := ∑ i, ENNReal.ofReal (p i) • MeasureTheory.Measure.dirac i
  have hint : ∀ F : ι → ℝ, ∫ i, F i ∂μ = ∑ i, p i * F i := by
    intro F
    simp only [μ]
    rw [MeasureTheory.integral_finsetSum_measure
      (fun i _ => (MeasureTheory.integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
    refine sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac,
      ENNReal.toReal_ofReal (hp i), smul_eq_mul]
  have : MeasureTheory.IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_sum,Finset.sum_apply,
      smul_apply, MeasureTheory.measure_univ, smul_eq_mul, mul_one]
    rw [←ENNReal.ofReal_sum_of_nonneg fun i _ => hp i, h1, ENNReal.ofReal_one]⟩
  have hs := (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := g)
    measurable_from_top.aemeasurable (Filter.Eventually.of_forall hg)).mgf_le 1
  rw [ProbabilityTheory.mgf, hint, hint] at hs
  have he : ∑ i, p i * Real.exp (1 * (g i - ∑ i, p i * g i)) =
      (∑ i, p i * Real.exp (g i)) * Real.exp (-∑ i, p i * g i) := by
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [one_mul, sub_eq_add_neg, Real.exp_add, mul_assoc]
  have hc : (((‖A + R - A‖₊ / 2) ^ 2 : NNReal) : ℝ) * 1 ^ 2 / 2 = R ^ 2 / 8 := by
    have : ((‖A + R - A‖₊ : NNReal) : ℝ) ^ 2 = R ^ 2 := by simp
    push_cast at this ⊢
    rw [div_pow, this]; ring
  rw [he, hc] at hs
  have := Real.log_le_log (by positivity) hs
  rw [Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at this
  linarith

/-- The one-term bound for positive weights and a multiple `t * g` with `|g| ≤ r`. -/
theorem log_sum_tilt_bounds {ι : Type*} [Fintype ι] [Nonempty ι] {w g : ι → ℝ} {r : ℝ}
    (hw : ∀ i, 0 < w i) (hg : ∀ i, |g i| ≤ r) (t : ℝ) :
    0 ≤ Real.log (∑ i, w i * Real.exp (t * g i)) - Real.log (∑ i, w i) -
        t * ((∑ i, w i * g i) / ∑ i, w i) ∧
      Real.log (∑ i, w i * Real.exp (t * g i)) - Real.log (∑ i, w i) -
        t * ((∑ i, w i * g i) / ∑ i, w i) ≤ (t * r) ^ 2 / 2 := by
  have hW : 0 < ∑ i, w i := sum_pos (fun i _ => hw i) univ_nonempty
  have hE : 0 < ∑ i, w i * Real.exp (t * g i) :=
    sum_pos (fun i _ => mul_pos (hw i) (Real.exp_pos _)) univ_nonempty
  have h := log_sum_exp_bounds (p := fun i => w i / ∑ j, w j) (g := fun i => t * g i)
    (A := -(|t| * r)) (R := 2 * (|t| * r)) (fun i => (div_pos (hw i) hW).le)
    (by rw [← sum_div, div_self hW.ne']) (fun i => by
      have : |t * g i| ≤ |t| * r := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hg i) (abs_nonneg t)
      rw [abs_le] at this
      constructor <;> linarith [this.1, this.2])
  have e1 : ∑ i, w i / (∑ j, w j) * Real.exp (t * g i) =
      (∑ i, w i * Real.exp (t * g i)) / ∑ j, w j := by
    rw [sum_div]; exact sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, w i / (∑ j, w j) * (t * g i) = t * ((∑ i, w i * g i) / ∑ j, w j) := by
    rw [sum_div, mul_sum]; exact sum_congr rfl fun i _ => by ring
  have e3 : (2 * (|t| * r)) ^ 2 / 8 = (t * r) ^ 2 / 2 := by
    rw [mul_pow, mul_pow, sq_abs]; ring
  rw [e1, e2, e3, Real.log_div hE.ne' hW.ne'] at h
  exact h

/-! ## The Bethe value -/

section defs
variable {ν α X : Type*} [Fintype ν] [Fintype α] [Fintype X] [DecidableEq ν] [DecidableEq α]
  {G : FactorGraph ν α}

/-- Total factor belief, summed over assignments of all variables as in the library. -/
noncomputable def factorZ (m : BPMessages ν α G X) (f : α → (ν → X) → ℝ) (a : α) : ℝ :=
  ∑ y, factorBelief m f a y

omit [Fintype ν] [DecidableEq ν] in
/-- Total variable belief. -/
noncomputable def variableZ (m : BPMessages ν α G X) (v : ν) : ℝ := ∑ x, variableBelief m v x

omit [Fintype ν] [Fintype α] [DecidableEq ν] [DecidableEq α] in
/-- Total edge belief: the sum of the product of the two messages on an incidence. -/
noncomputable def edgeZ (m : BPMessages ν α G X) (v : ν) (a : α) : ℝ :=
  ∑ x, m.varToFactor v a x * m.factorToVar a v x

/-- The logarithm of the Bethe partition function as a function of the messages. -/
noncomputable def logZB (m : BPMessages ν α G X) (f : α → (ν → X) → ℝ) : ℝ :=
  ∑ a, Real.log (factorZ m f a) + ∑ v, Real.log (variableZ m v) -
    ∑ v, ∑ a ∈ incidentFactors G v, Real.log (edgeZ m v a)

/-- Number of incidences of the factor graph. -/
def edgeCount (G : FactorGraph ν α) : ℕ := ∑ v, (incidentFactors G v).card

/-- Sum of the squared degrees of all factors and all variables. -/
def degreeSquares (G : FactorGraph ν α) : ℕ :=
  ∑ a, (factorScope G a).card ^ 2 + ∑ v, (incidentFactors G v).card ^ 2

omit [Fintype ν] [Fintype α] [Fintype X] [DecidableEq ν] [DecidableEq α] in
/-- Messages on incidences are strictly positive. -/
def PosOn (m : BPMessages ν α G X) : Prop :=
  ∀ v a, G.incidence a v = true → ∀ x, 0 < m.varToFactor v a x ∧ 0 < m.factorToVar a v x

/-- Messages on incidences solve the update equations up to one positive factor per message. -/
def IsScaledFixedPoint [DecidableEq X] (m : BPMessages ν α G X) (f : α → (ν → X) → ℝ) : Prop :=
  ∀ v a, G.incidence a v = true →
    (∃ c, 0 < c ∧ ∀ x, m.varToFactor v a x = c * bpVariableUpdate m v a x) ∧
    ∃ c, 0 < c ∧ ∀ x, m.factorToVar a v x = c * bpFactorUpdate m f a v x

/-- A fixed point of the library's update is a fixed point up to scale, with all scales one. -/
theorem _root_.SKEFTHawking.BeliefPropagation.IsBPFixedPoint.isScaledFixedPoint [DecidableEq X]
    {m : BPMessages ν α G X} {f : α → (ν → X) → ℝ} (h : IsBPFixedPoint m f) :
    IsScaledFixedPoint m f := fun v a _ =>
  ⟨⟨1, one_pos, fun x => by
      rw [one_mul]; exact (congrFun (congrFun (congrFun
        (congrArg BPMessages.varToFactor h) v) a) x).symm⟩,
    1, one_pos, fun x => by
      rw [one_mul]; exact (congrFun (congrFun (congrFun
        (congrArg BPMessages.factorToVar h) a) v) x).symm⟩

omit [Fintype ν] [Fintype α] [Fintype X] [DecidableEq ν] [DecidableEq α] in
/-- Multiply every message by `e ^ (t * η)`. The direction `η` is itself a real bundle. -/
noncomputable def tilt (m η : BPMessages ν α G X) (t : ℝ) : BPMessages ν α G X where
  varToFactor v a x := m.varToFactor v a x * Real.exp (t * η.varToFactor v a x)
  factorToVar a v x := m.factorToVar a v x * Real.exp (t * η.factorToVar a v x)

omit [Fintype ν] [Fintype α] [Fintype X] [DecidableEq ν] [DecidableEq α] in
/-- Multiply every message by its own constant. -/
def rescale (m : BPMessages ν α G X) (c : ν → α → ℝ) (d : α → ν → ℝ) : BPMessages ν α G X where
  varToFactor v a x := c v a * m.varToFactor v a x
  factorToVar a v x := d a v * m.factorToVar a v x

/-- Normalized factor belief. -/
noncomputable def normFactorBelief (m : BPMessages ν α G X) (f : α → (ν → X) → ℝ) (a : α)
    (y : ν → X) : ℝ := factorBelief m f a y / factorZ m f a

/-- Marginal of the normalized factor belief at one variable. -/
noncomputable def factorMarginal [DecidableEq X] (m : BPMessages ν α G X) (f : α → (ν → X) → ℝ)
    (a : α) (v : ν) (x : X) : ℝ := ∑ y : ν → X with y v = x, normFactorBelief m f a y

omit [Fintype ν] [DecidableEq ν] in
/-- Normalized variable belief. -/
noncomputable def normVariableBelief (m : BPMessages ν α G X) (v : ν) (x : X) : ℝ :=
  variableBelief m v x / variableZ m v

omit [Fintype ν] [Fintype α] [DecidableEq ν] [DecidableEq α] in
/-- Normalized edge belief. -/
noncomputable def edgeBelief (m : BPMessages ν α G X) (v : ν) (a : α) (x : X) : ℝ :=
  m.varToFactor v a x * m.factorToVar a v x / edgeZ m v a

/-- First-order term of `log Z_B` in the direction `η`. -/
noncomputable def firstOrder [DecidableEq X] (m : BPMessages ν α G X) (f : α → (ν → X) → ℝ)
    (η : BPMessages ν α G X) : ℝ :=
  ∑ v, ∑ a ∈ incidentFactors G v, ∑ x,
    (η.varToFactor v a x * (factorMarginal m f a v x - edgeBelief m v a x) +
      η.factorToVar a v x * (normVariableBelief m v x - edgeBelief m v a x))

end defs

section basic
variable {ν α X : Type*} [Fintype ν] [Fintype α] [Fintype X] [DecidableEq ν] [DecidableEq α]
  {G : FactorGraph ν α} {m : BPMessages ν α G X} {f : α → (ν → X) → ℝ}

omit [Fintype ν] [DecidableEq ν] in
/-- Membership in the factors around a variable is incidence. -/
theorem mem_incident {v : ν} {a : α} : a ∈ incidentFactors G v ↔ G.incidence a v = true := by
  simp [incidentFactors]

omit [Fintype α] [DecidableEq ν] [DecidableEq α] in
/-- Membership in the scope of a factor is incidence. -/
theorem mem_scope {v : ν} {a : α} : v ∈ factorScope G a ↔ G.incidence a v = true := by
  simp [factorScope]

omit [DecidableEq ν] in
/-- Sums over incidences can be taken factor by factor or variable by variable. -/
theorem sum_incidence_comm (F : ν → α → ℝ) :
    ∑ a, ∑ v ∈ factorScope G a, F v a = ∑ v, ∑ a ∈ incidentFactors G v, F v a :=
  sum_comm' fun a v => by simp [mem_scope, mem_incident]

omit [Fintype α] [Fintype X] [DecidableEq α] in
/-- Factor beliefs are positive. -/
theorem factorBelief_pos (hf : ∀ a y, 0 < f a y) (hm : PosOn m) (a : α) (y : ν → X) :
    0 < factorBelief m f a y :=
  mul_pos (hf a y) (prod_pos fun v hv => (hm v a (mem_scope.1 hv) _).1)

omit [Fintype ν] [Fintype X] [DecidableEq ν] in
/-- Variable beliefs are positive. -/
theorem variableBelief_pos (hm : PosOn m) (v : ν) (x : X) : 0 < variableBelief m v x :=
  prod_pos fun a ha => (hm v a (mem_incident.1 ha) x).2

variable [Nonempty X]

omit [Fintype α] [DecidableEq α] in
/-- Total factor beliefs are positive. -/
theorem factorZ_pos (hf : ∀ a y, 0 < f a y) (hm : PosOn m) (a : α) : 0 < factorZ m f a :=
  sum_pos (fun y _ => factorBelief_pos hf hm a y) univ_nonempty

omit [Fintype ν] [DecidableEq ν] in
/-- Total variable beliefs are positive. -/
theorem variableZ_pos (hm : PosOn m) (v : ν) : 0 < variableZ m v :=
  sum_pos (fun x _ => variableBelief_pos hm v x) univ_nonempty

omit [Fintype ν] [Fintype α] [DecidableEq ν] [DecidableEq α] in
/-- Total edge beliefs are positive. -/
theorem edgeZ_pos (hm : PosOn m) {v : ν} {a : α} (h : G.incidence a v = true) :
    0 < edgeZ m v a :=
  sum_pos (fun x _ => mul_pos (hm v a h x).1 (hm v a h x).2) univ_nonempty

/-- **Scale invariance.** Multiplying each message by its own positive constant does not change
the Bethe value. -/
theorem logZB_rescale (hf : ∀ a y, 0 < f a y) (hm : PosOn m) {c : ν → α → ℝ} {d : α → ν → ℝ}
    (hc : ∀ v a, G.incidence a v = true → 0 < c v a ∧ 0 < d a v) :
    logZB (rescale m c d) f = logZB m f := by
  have h1 : ∀ a, Real.log (factorZ (rescale m c d) f a) =
      ∑ v ∈ factorScope G a, Real.log (c v a) + Real.log (factorZ m f a) := by
    intro a
    have : factorZ (rescale m c d) f a = (∏ v ∈ factorScope G a, c v a) * factorZ m f a := by
      unfold factorZ
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      change f a y * ∏ v ∈ factorScope G a, c v a * m.varToFactor v a (y v) =
        _ * (f a y * ∏ v ∈ factorScope G a, m.varToFactor v a (y v))
      rw [prod_mul_distrib]; ring
    have hp : ∀ v ∈ factorScope G a, 0 < c v a := fun v hv => (hc v a (mem_scope.1 hv)).1
    rw [this, Real.log_mul (prod_pos hp).ne' (factorZ_pos hf hm a).ne',
      Real.log_prod fun v hv => (hp v hv).ne']
  have h2 : ∀ v, Real.log (variableZ (rescale m c d) v) =
      ∑ a ∈ incidentFactors G v, Real.log (d a v) + Real.log (variableZ m v) := by
    intro v
    have : variableZ (rescale m c d) v = (∏ a ∈ incidentFactors G v, d a v) * variableZ m v := by
      unfold variableZ
      rw [mul_sum]
      exact sum_congr rfl fun x _ => prod_mul_distrib
    have hp : ∀ a ∈ incidentFactors G v, 0 < d a v := fun a ha => (hc v a (mem_incident.1 ha)).2
    rw [this, Real.log_mul (prod_pos hp).ne' (variableZ_pos hm v).ne',
      Real.log_prod fun a ha => (hp a ha).ne']
  have h3 : ∀ v, ∑ a ∈ incidentFactors G v, Real.log (edgeZ (rescale m c d) v a) =
      ∑ a ∈ incidentFactors G v, Real.log (c v a) + ∑ a ∈ incidentFactors G v, Real.log (d a v) +
        ∑ a ∈ incidentFactors G v, Real.log (edgeZ m v a) := by
    intro v
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun a ha => ?_
    have hi := mem_incident.1 ha
    have : edgeZ (rescale m c d) v a = c v a * d a v * edgeZ m v a := by
      unfold edgeZ
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by simp only [rescale]; ring
    rw [this, Real.log_mul (mul_pos (hc v a hi).1 (hc v a hi).2).ne' (edgeZ_pos hm hi).ne',
      Real.log_mul (hc v a hi).1.ne' (hc v a hi).2.ne']
  unfold logZB
  simp only [h1, h2, h3, sum_add_distrib]
  rw [sum_incidence_comm fun v a => Real.log (c v a)]
  ring

end basic

/-! ## Second-order expansion at any positive bundle -/

section expansion
variable {ν α X : Type*} [Fintype ν] [Fintype α] [Fintype X] [DecidableEq ν] [DecidableEq α]
  [DecidableEq X] {G : FactorGraph ν α} {m : BPMessages ν α G X} {f : α → (ν → X) → ℝ}

omit [Fintype α] [DecidableEq α] in
/-- A mean of a sum of one-variable functions only sees the one-variable marginals. -/
theorem sum_mul_sum_coord (s : Finset ν) (w : (ν → X) → ℝ) (h : ν → X → ℝ) :
    ∑ y, w y * ∑ v ∈ s, h v (y v) =
      ∑ v ∈ s, ∑ x, h v x * ∑ y : ν → X with y v = x, w y := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_fiberwise univ (fun y : ν → X => y v) fun y => w y * h v (y v)]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y hy => ?_
  rw [(mem_filter.1 hy).2, mul_comm]

/-- The first-order term is the sum of the means of the three kinds of exponent. -/
theorem firstOrder_eq (m : BPMessages ν α G X) (f : α → (ν → X) → ℝ) (η : BPMessages ν α G X) :
    firstOrder m f η =
      ∑ a, (∑ y, factorBelief m f a y * ∑ v ∈ factorScope G a, η.varToFactor v a (y v)) /
          factorZ m f a +
        ∑ v, (∑ x, variableBelief m v x * ∑ a ∈ incidentFactors G v, η.factorToVar a v x) /
          variableZ m v -
        ∑ v, ∑ a ∈ incidentFactors G v, (∑ x, m.varToFactor v a x * m.factorToVar a v x *
          (η.varToFactor v a x + η.factorToVar a v x)) / edgeZ m v a := by
  have h1 : ∀ a, (∑ y, factorBelief m f a y * ∑ v ∈ factorScope G a, η.varToFactor v a (y v)) /
      factorZ m f a =
        ∑ v ∈ factorScope G a, ∑ x, η.varToFactor v a x * factorMarginal m f a v x := by
    intro a
    have := sum_mul_sum_coord (factorScope G a) (normFactorBelief m f a)
      fun v x => η.varToFactor v a x
    unfold factorMarginal
    rw [← this, sum_div]
    exact sum_congr rfl fun y _ => by unfold normFactorBelief; ring
  have h2 : ∀ v, (∑ x, variableBelief m v x * ∑ a ∈ incidentFactors G v, η.factorToVar a v x) /
      variableZ m v =
        ∑ a ∈ incidentFactors G v, ∑ x, η.factorToVar a v x * normVariableBelief m v x := by
    intro v
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul]; unfold normVariableBelief; ring
  have h3 : ∀ v a, (∑ x, m.varToFactor v a x * m.factorToVar a v x *
      (η.varToFactor v a x + η.factorToVar a v x)) / edgeZ m v a =
        ∑ x, (η.varToFactor v a x + η.factorToVar a v x) * edgeBelief m v a x := by
    intro v a
    rw [sum_div]
    exact sum_congr rfl fun x _ => by unfold edgeBelief; ring
  simp only [h1, h2, h3]
  rw [sum_incidence_comm fun v a => ∑ x, η.varToFactor v a x * factorMarginal m f a v x]
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  unfold firstOrder
  exact sum_congr rfl fun v _ => sum_congr rfl fun a _ => sum_congr rfl fun x _ => by ring

variable [Nonempty X]

/-- **Second-order remainder at any positive bundle.** The remainder after the first-order term is
bounded above by the factor and variable terms and below by the edge terms. -/
theorem logZB_tilt_bounds (hf : ∀ a y, 0 < f a y) (hm : PosOn m) {η : BPMessages ν α G X} {ε : ℝ}
    (hη : ∀ v a, G.incidence a v = true → ∀ x,
      |η.varToFactor v a x| ≤ ε ∧ |η.factorToVar a v x| ≤ ε) (t : ℝ) :
    -((t * ε) ^ 2 / 2 * (4 * edgeCount G)) ≤
        logZB (tilt m η t) f - logZB m f - t * firstOrder m f η ∧
      logZB (tilt m η t) f - logZB m f - t * firstOrder m f η ≤
        (t * ε) ^ 2 / 2 * degreeSquares G := by
  have hA : ∀ a, factorZ (tilt m η t) f a = ∑ y, factorBelief m f a y *
      Real.exp (t * ∑ v ∈ factorScope G a, η.varToFactor v a (y v)) := by
    intro a
    refine sum_congr rfl fun y _ => ?_
    change f a y * ∏ v ∈ factorScope G a, m.varToFactor v a (y v) *
      Real.exp (t * η.varToFactor v a (y v)) =
        f a y * (∏ v ∈ factorScope G a, m.varToFactor v a (y v)) * _
    rw [prod_mul_distrib, mul_sum, Real.exp_sum, mul_assoc]
  have hV : ∀ v, variableZ (tilt m η t) v = ∑ x, variableBelief m v x *
      Real.exp (t * ∑ a ∈ incidentFactors G v, η.factorToVar a v x) := by
    intro v
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, Real.exp_sum]
    exact prod_mul_distrib
  have hE : ∀ v a, edgeZ (tilt m η t) v a = ∑ x, m.varToFactor v a x * m.factorToVar a v x *
      Real.exp (t * (η.varToFactor v a x + η.factorToVar a v x)) := by
    intro v a
    refine sum_congr rfl fun x _ => ?_
    simp only [tilt]
    rw [mul_add, Real.exp_add]; ring
  have bA := fun a => log_sum_tilt_bounds (factorBelief_pos hf hm a)
    (g := fun y => ∑ v ∈ factorScope G a, η.varToFactor v a (y v))
    (r := (factorScope G a).card * ε) (fun y => by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun v hv => (hη v a (mem_scope.1 hv) _).1) t
  have bV := fun v => log_sum_tilt_bounds (variableBelief_pos hm v)
    (g := fun x => ∑ a ∈ incidentFactors G v, η.factorToVar a v x)
    (r := (incidentFactors G v).card * ε) (fun x => by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun a ha => (hη v a (mem_incident.1 ha) _).2) t
  have bE := fun v a (h : a ∈ incidentFactors G v) => log_sum_tilt_bounds
    (w := fun x => m.varToFactor v a x * m.factorToVar a v x)
    (fun x => mul_pos (hm v a (mem_incident.1 h) x).1 (hm v a (mem_incident.1 h) x).2)
    (g := fun x => η.varToFactor v a x + η.factorToVar a v x) (r := 2 * ε) (fun x => by
      have := hη v a (mem_incident.1 h) x
      exact (abs_add_le _ _).trans (by linarith [this.1, this.2])) t
  have key : logZB (tilt m η t) f - logZB m f - t * firstOrder m f η =
      ∑ a, (Real.log (factorZ (tilt m η t) f a) - Real.log (factorZ m f a) -
        t * ((∑ y, factorBelief m f a y * ∑ v ∈ factorScope G a, η.varToFactor v a (y v)) /
          factorZ m f a)) +
      ∑ v, (Real.log (variableZ (tilt m η t) v) - Real.log (variableZ m v) -
        t * ((∑ x, variableBelief m v x * ∑ a ∈ incidentFactors G v, η.factorToVar a v x) /
          variableZ m v)) -
      ∑ v, ∑ a ∈ incidentFactors G v, (Real.log (edgeZ (tilt m η t) v a) -
        Real.log (edgeZ m v a) - t * ((∑ x, m.varToFactor v a x * m.factorToVar a v x *
          (η.varToFactor v a x + η.factorToVar a v x)) / edgeZ m v a)) := by
    rw [firstOrder_eq]
    unfold logZB
    simp only [sum_sub_distrib, ← mul_sum]
    ring
  simp only [← hA] at bA
  simp only [← hV] at bV
  simp only [← hE] at bE
  rw [key]
  have sA0 := sum_nonneg fun a (_ : a ∈ univ) => (bA a).1
  have sV0 := sum_nonneg fun v (_ : v ∈ univ) => (bV v).1
  have sE0 := sum_nonneg fun v (_ : v ∈ univ) => sum_nonneg fun a ha => (bE v a ha).1
  have sA1 := sum_le_sum fun a (_ : a ∈ univ) => (bA a).2
  have sV1 := sum_le_sum fun v (_ : v ∈ univ) => (bV v).2
  have sE1 := sum_le_sum fun v (_ : v ∈ univ) => sum_le_sum fun a ha => (bE v a ha).2
  have cA : ∑ a, (t * ((factorScope G a).card * ε)) ^ 2 / 2 + ∑ v,
      (t * ((incidentFactors G v).card * ε)) ^ 2 / 2 = (t * ε) ^ 2 / 2 * degreeSquares G := by
    unfold degreeSquares
    push_cast
    rw [mul_add, mul_sum, mul_sum]
    congr 1 <;> exact sum_congr rfl fun _ _ => by ring
  have cE : ∑ v, ∑ _a ∈ incidentFactors G v, (t * (2 * ε)) ^ 2 / 2 =
      (t * ε) ^ 2 / 2 * (4 * edgeCount G) := by
    unfold edgeCount
    push_cast
    simp only [sum_const, nsmul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [← cA, ← cE]
  simp only [factorZ, variableZ, edgeZ] at *
  constructor <;> linarith

/-- The derivative of `log Z_B` along `e ^ (t * η)` at any positive bundle is the first-order
term. -/
theorem hasDerivAt_logZB (hf : ∀ a y, 0 < f a y) (hm : PosOn m) (η : BPMessages ν α G X) :
    HasDerivAt (fun t => logZB (tilt m η t) f) (firstOrder m f η) 0 := by
  obtain ⟨A, hA⟩ := Finite.exists_le fun s : ν × α × X => |η.varToFactor s.1 s.2.1 s.2.2|
  obtain ⟨B, hB⟩ := Finite.exists_le fun s : ν × α × X => |η.factorToVar s.2.1 s.1 s.2.2|
  have hb := logZB_tilt_bounds hf hm (η := η) (ε := max A B) fun v a _ x =>
    ⟨(hA (v, a, x)).trans (le_max_left _ _), (hB (v, a, x)).trans (le_max_right _ _)⟩
  have h0 : logZB (tilt m η 0) f = logZB m f := by simp [tilt]
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun t : ℝ => t ^ 2) ?_
    (Asymptotics.isLittleO_pow_id one_lt_two)
  refine Asymptotics.IsBigO.of_bound
    (max A B ^ 2 / 2 * (4 * edgeCount G) + max A B ^ 2 / 2 * degreeSquares G)
    (Filter.Eventually.of_forall fun t => ?_)
  have h1 : 0 ≤ (t * max A B) ^ 2 / 2 * (4 * edgeCount G) := by positivity
  have h2 : 0 ≤ (t * max A B) ^ 2 / 2 * degreeSquares G := by positivity
  have e : (max A B ^ 2 / 2 * (4 * edgeCount G) + max A B ^ 2 / 2 * degreeSquares G) * t ^ 2 =
      (t * max A B) ^ 2 / 2 * (4 * edgeCount G) + (t * max A B) ^ 2 / 2 * degreeSquares G := by
    ring
  rw [zero_add, h0, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t),
    e, abs_le]
  constructor <;> linarith [(hb t).1, (hb t).2]

end expansion

/-! ## Fixed points -/

section fixed
variable {ν α X : Type*} [Fintype ν] [Fintype α] [Fintype X] [DecidableEq ν] [DecidableEq α]
  [DecidableEq X] {G : FactorGraph ν α} {m : BPMessages ν α G X} {f : α → (ν → X) → ℝ}

omit [Fintype α] [DecidableEq α] in
/-- Summing a factor belief with one value fixed gives the message times the factor update. -/
theorem sum_factorBelief_fiber (m : BPMessages ν α G X) (f : α → (ν → X) → ℝ) {v : ν} {a : α}
    (h : G.incidence a v = true) (x : X) :
    ∑ y : ν → X with y v = x, factorBelief m f a y =
      m.varToFactor v a x * bpFactorUpdate m f a v x := by
  unfold bpFactorUpdate
  rw [mul_sum]
  refine sum_congr rfl fun y hy => ?_
  have he : otherVars G a v = (factorScope G a).erase v := by
    ext u; simp [otherVars, factorScope]
  change f a y * ∏ u ∈ factorScope G a, m.varToFactor u a (y u) = _
  rw [he, ← mul_prod_erase _ _ (mem_scope.2 h), (mem_filter.1 hy).2]
  ring

omit [Fintype ν] [DecidableEq ν] [Fintype X] [DecidableEq X] in
/-- A variable belief is one incoming message times the variable update. -/
theorem variableBelief_eq_mul (m : BPMessages ν α G X) {v : ν} {a : α}
    (h : G.incidence a v = true) (x : X) :
    variableBelief m v x = m.factorToVar a v x * bpVariableUpdate m v a x := by
  have he : otherFactors G v a = (incidentFactors G v).erase a := by
    ext u; simp [otherFactors, incidentFactors]
  rw [variableBelief_factorization m v a x h, bpVariableUpdate, he]

omit [Fintype α] [DecidableEq α] in
/-- The factor marginal is the message times the factor update, normalized. -/
theorem factorMarginal_eq (m : BPMessages ν α G X) (f : α → (ν → X) → ℝ) {v : ν} {a : α}
    (h : G.incidence a v = true) (x : X) : factorMarginal m f a v x =
      m.varToFactor v a x * bpFactorUpdate m f a v x / factorZ m f a := by
  unfold factorMarginal normFactorBelief
  rw [← sum_div, sum_factorBelief_fiber m f h]

omit [Fintype α] [DecidableEq α] in
/-- The total factor belief, summed first over one incident variable. -/
theorem factorZ_eq_sum (m : BPMessages ν α G X) (f : α → (ν → X) → ℝ) {v : ν} {a : α}
    (h : G.incidence a v = true) :
    factorZ m f a = ∑ x, m.varToFactor v a x * bpFactorUpdate m f a v x := by
  unfold factorZ
  rw [← sum_fiberwise univ (fun y : ν → X => y v)]
  exact sum_congr rfl fun x _ => sum_factorBelief_fiber m f h x

variable [Nonempty X]

/-- **Fixed points are the bundles with matching marginals.** A positive bundle solves the update
equations up to scale exactly when, on every incidence, the factor belief and the variable belief
both have the edge belief as marginal. -/
theorem isScaledFixedPoint_iff_marginals (hf : ∀ a y, 0 < f a y) (hm : PosOn m) :
    IsScaledFixedPoint m f ↔ ∀ v a, G.incidence a v = true → ∀ x,
      factorMarginal m f a v x = edgeBelief m v a x ∧
        normVariableBelief m v x = edgeBelief m v a x := by
  refine forall_congr' fun v => forall_congr' fun a => forall_congr' fun h => ?_
  have hE := edgeZ_pos hm h
  have hA := factorZ_pos hf hm a
  have hV := variableZ_pos hm v
  constructor
  · rintro ⟨⟨c, hc, h1⟩, d, hd, h2⟩ x
    have e1 : edgeZ m v a = d * factorZ m f a := by
      rw [factorZ_eq_sum m f h, mul_sum]
      exact sum_congr rfl fun x _ => by rw [h2]; ring
    have e2 : edgeZ m v a = c * variableZ m v := by
      unfold variableZ
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by rw [variableBelief_eq_mul m h, h1]; ring
    constructor
    · rw [factorMarginal_eq m f h, edgeBelief, e1, h2, div_eq_div_iff hA.ne' (by positivity)]
      ring
    · rw [normVariableBelief, variableBelief_eq_mul m h, edgeBelief, e2, h1,
        div_eq_div_iff hV.ne' (by positivity)]
      ring
  · intro hx
    refine ⟨⟨edgeZ m v a / variableZ m v, div_pos hE hV, fun x => ?_⟩,
      edgeZ m v a / factorZ m f a, div_pos hE hA, fun x => ?_⟩
    · have h1 := (hx x).2
      rw [normVariableBelief, variableBelief_eq_mul m h, edgeBelief,
        div_eq_div_iff hV.ne' hE.ne'] at h1
      have h2 : m.factorToVar a v x * (bpVariableUpdate m v a x * edgeZ m v a) =
          m.factorToVar a v x * (m.varToFactor v a x * variableZ m v) := by linarith
      have h3 := mul_left_cancel₀ (hm v a h x).2.ne' h2
      rw [div_mul_eq_mul_div, eq_div_iff hV.ne']
      linarith
    · have h1 := (hx x).1
      rw [factorMarginal_eq m f h, edgeBelief, div_eq_div_iff hA.ne' hE.ne'] at h1
      have h2 : m.varToFactor v a x * (bpFactorUpdate m f a v x * edgeZ m v a) =
          m.varToFactor v a x * (m.factorToVar a v x * factorZ m f a) := by linarith
      have h3 := mul_left_cancel₀ (hm v a h x).1.ne' h2
      rw [div_mul_eq_mul_div, eq_div_iff hA.ne']
      linarith

/-- **The first order cancels at a fixed point**, in every direction. -/
theorem firstOrder_eq_zero (hf : ∀ a y, 0 < f a y) (hm : PosOn m) (h : IsScaledFixedPoint m f)
    (η : BPMessages ν α G X) : firstOrder m f η = 0 := by
  refine sum_eq_zero fun v _ => sum_eq_zero fun a ha => sum_eq_zero fun x _ => ?_
  have := (isScaledFixedPoint_iff_marginals hf hm).1 h v a (mem_incident.1 ha) x
  rw [this.1, this.2]; ring

/-- **Stationary points are fixed points.** A positive bundle solves the update equations up to
scale exactly when every directional derivative of `log Z_B` vanishes there. -/
theorem isScaledFixedPoint_iff_stationary (hf : ∀ a y, 0 < f a y) (hm : PosOn m) :
    IsScaledFixedPoint m f ↔
      ∀ η : BPMessages ν α G X, HasDerivAt (fun t => logZB (tilt m η t) f) 0 0 := by
  refine ⟨fun h η => firstOrder_eq_zero hf hm h η ▸ hasDerivAt_logZB hf hm η, fun h => ?_⟩
  rw [isScaledFixedPoint_iff_marginals hf hm]
  let η : BPMessages ν α G X :=
    ⟨fun v a x => factorMarginal m f a v x - edgeBelief m v a x,
      fun a v x => normVariableBelief m v x - edgeBelief m v a x⟩
  have h0 : firstOrder m f η = 0 := (hasDerivAt_logZB hf hm η).unique (h η)
  have hn : ∀ v a x, 0 ≤ η.varToFactor v a x * (factorMarginal m f a v x - edgeBelief m v a x) +
      η.factorToVar a v x * (normVariableBelief m v x - edgeBelief m v a x) := fun v a x =>
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  intro v a hi x
  have h1 := (sum_eq_zero_iff_of_nonneg fun v _ => sum_nonneg fun a _ =>
    sum_nonneg fun x _ => hn v a x).1 h0 v (mem_univ v)
  have h2 := (sum_eq_zero_iff_of_nonneg fun a _ =>
    sum_nonneg fun x _ => hn v a x).1 h1 a (mem_incident.2 hi)
  have h3 := (sum_eq_zero_iff_of_nonneg fun x _ => hn v a x).1 h2 x (mem_univ x)
  have h4 := (add_eq_zero_iff_of_nonneg (mul_self_nonneg _) (mul_self_nonneg _)).1 h3
  exact ⟨sub_eq_zero.1 (mul_self_eq_zero.1 h4.1), sub_eq_zero.1 (mul_self_eq_zero.1 h4.2)⟩

omit [Nonempty X] [DecidableEq X] in
/-- The Bethe value only depends on the messages on incidences. -/
theorem logZB_congr {m m' : BPMessages ν α G X} (h : ∀ v a, G.incidence a v = true → ∀ x,
    m.varToFactor v a x = m'.varToFactor v a x ∧ m.factorToVar a v x = m'.factorToVar a v x) :
    logZB m f = logZB m' f := by
  have h1 : ∀ a, factorZ m f a = factorZ m' f a := fun a => sum_congr rfl fun y _ =>
    congrArg (f a y * ·) (prod_congr rfl fun v hv => (h v a (mem_scope.1 hv) _).1)
  have h2 : ∀ v, variableZ m v = variableZ m' v := fun v => sum_congr rfl fun x _ =>
    prod_congr rfl fun a ha => (h v a (mem_incident.1 ha) x).2
  have h3 : ∀ v, ∑ a ∈ incidentFactors G v, Real.log (edgeZ m v a) =
      ∑ a ∈ incidentFactors G v, Real.log (edgeZ m' v a) := fun v => sum_congr rfl fun a ha =>
    congrArg Real.log (sum_congr rfl fun x _ => by
      rw [(h v a (mem_incident.1 ha) x).1, (h v a (mem_incident.1 ha) x).2])
  simp only [logZB, h1, h2, h3]

/-- A number within a factor `e ^ (± ε)` of a positive number has log ratio at most `ε`. -/
theorem abs_log_div_le {p q ε : ℝ} (hp : 0 < p)
    (h : q ∈ Set.Icc (Real.exp (-ε) * p) (Real.exp ε * p)) : |Real.log (q / p)| ≤ ε := by
  have hq : 0 < q := lt_of_lt_of_le (by positivity) h.1
  rw [abs_le, Real.le_log_iff_exp_le (div_pos hq hp), Real.log_le_iff_le_exp (div_pos hq hp),
    le_div_iff₀ hp, div_le_iff₀ hp]
  exact h

/-- **Second-order error of a stopped run, both signs.** If every message of `m'` is within a
factor `e ^ (± ε)` of the same message of a positive fixed point `m`, then the Bethe value of `m'`
exceeds that of `m` by at most `ε ^ 2 / 2` times the sum of squared degrees, and falls short by at
most `2 * ε ^ 2` per incidence. -/
theorem logZB_sub_bounds (hf : ∀ a y, 0 < f a y) (hm : PosOn m) (h : IsScaledFixedPoint m f)
    {m' : BPMessages ν α G X} {ε : ℝ} (hc : ∀ v a, G.incidence a v = true → ∀ x,
      m'.varToFactor v a x ∈
          Set.Icc (Real.exp (-ε) * m.varToFactor v a x) (Real.exp ε * m.varToFactor v a x) ∧
        m'.factorToVar a v x ∈
          Set.Icc (Real.exp (-ε) * m.factorToVar a v x) (Real.exp ε * m.factorToVar a v x)) :
    -(ε ^ 2 / 2 * (4 * edgeCount G)) ≤ logZB m' f - logZB m f ∧
      logZB m' f - logZB m f ≤ ε ^ 2 / 2 * degreeSquares G := by
  let η : BPMessages ν α G X :=
    ⟨fun v a x => Real.log (m'.varToFactor v a x / m.varToFactor v a x),
      fun a v x => Real.log (m'.factorToVar a v x / m.factorToVar a v x)⟩
  have hb := logZB_tilt_bounds hf hm (η := η) (ε := ε) (fun v a hi x =>
    ⟨abs_log_div_le (hm v a hi x).1 (hc v a hi x).1,
      abs_log_div_le (hm v a hi x).2 (hc v a hi x).2⟩) 1
  have aux : ∀ {p q : ℝ}, 0 < p → q ∈ Set.Icc (Real.exp (-ε) * p) (Real.exp ε * p) →
      p * Real.exp (1 * Real.log (q / p)) = q := fun {p q} hp hq => by
    have : 0 < q := lt_of_lt_of_le (by positivity) hq.1
    rw [one_mul, Real.exp_log (div_pos this hp), mul_div_cancel₀ _ hp.ne']
  have he : logZB (tilt m η 1) f = logZB m' f := logZB_congr fun v a hi x =>
    ⟨aux (hm v a hi x).1 (hc v a hi x).1, aux (hm v a hi x).2 (hc v a hi x).2⟩
  rw [he, firstOrder_eq_zero hf hm h, one_mul, mul_zero, sub_zero] at hb
  exact hb

/-- **Second-order error of a stopped run.** The bound of `logZB_sub_bounds` in absolute value.
It compares with the Bethe value at the fixed point, not with the exact `log Z`. -/
theorem abs_logZB_sub_le (hf : ∀ a y, 0 < f a y) (hm : PosOn m) (h : IsScaledFixedPoint m f)
    {m' : BPMessages ν α G X} {ε : ℝ} (hc : ∀ v a, G.incidence a v = true → ∀ x,
      m'.varToFactor v a x ∈
          Set.Icc (Real.exp (-ε) * m.varToFactor v a x) (Real.exp ε * m.varToFactor v a x) ∧
        m'.factorToVar a v x ∈
          Set.Icc (Real.exp (-ε) * m.factorToVar a v x) (Real.exp ε * m.factorToVar a v x)) :
    |logZB m' f - logZB m f| ≤
      ε ^ 2 / 2 * max (degreeSquares G : ℝ) (4 * edgeCount G) := by
  obtain ⟨h1, h2⟩ := logZB_sub_bounds hf hm h hc
  have hε : 0 ≤ ε ^ 2 / 2 := by positivity
  have k1 := mul_le_mul_of_nonneg_left (le_max_left (degreeSquares G : ℝ) (4 * edgeCount G)) hε
  have k2 := mul_le_mul_of_nonneg_left (le_max_right (degreeSquares G : ℝ) (4 * edgeCount G)) hε
  rw [abs_le]
  constructor <;> linarith

end fixed

/-! ## The Bethe free energy of the beliefs -/

section value
variable {ν α X : Type*} [Fintype ν] [Fintype α] [Fintype X] [DecidableEq ν] [DecidableEq α]
  {G : FactorGraph ν α} {m : BPMessages ν α G X} {f : α → (ν → X) → ℝ}

variable [Nonempty X]

omit [Fintype ν] [DecidableEq ν] in
/-- Normalized variable beliefs are positive. -/
theorem normVariableBelief_pos (hm : PosOn m) (v : ν) (x : X) : 0 < normVariableBelief m v x :=
  div_pos (variableBelief_pos hm v x) (variableZ_pos hm v)

omit [Fintype ν] [DecidableEq ν] in
/-- Normalized variable beliefs sum to one. -/
theorem sum_normVariableBelief (hm : PosOn m) (v : ν) : ∑ x, normVariableBelief m v x = 1 := by
  unfold normVariableBelief
  rw [← sum_div]; exact div_self (variableZ_pos hm v).ne'

omit [Fintype α] [DecidableEq α] in
/-- Normalized factor beliefs are positive. -/
theorem normFactorBelief_pos (hf : ∀ a y, 0 < f a y) (hm : PosOn m) (a : α) (y : ν → X) :
    0 < normFactorBelief m f a y := div_pos (factorBelief_pos hf hm a y) (factorZ_pos hf hm a)

omit [Fintype α] [DecidableEq α] in
/-- Normalized factor beliefs sum to one. -/
theorem sum_normFactorBelief (hf : ∀ a y, 0 < f a y) (hm : PosOn m) (a : α) :
    ∑ y, normFactorBelief m f a y = 1 := by
  unfold normFactorBelief
  rw [← sum_div]; exact div_self (factorZ_pos hf hm a).ne'

omit [Fintype α] [DecidableEq α] in
/-- Logarithm of a normalized factor belief relative to its factor. -/
theorem log_normFactorBelief (hf : ∀ a y, 0 < f a y) (hm : PosOn m) (a : α) (y : ν → X) :
    Real.log (normFactorBelief m f a y) - Real.log (f a y) =
      ∑ v ∈ factorScope G a, Real.log (m.varToFactor v a (y v)) - Real.log (factorZ m f a) := by
  have hp : ∀ v ∈ factorScope G a, 0 < m.varToFactor v a (y v) :=
    fun v hv => (hm v a (mem_scope.1 hv) _).1
  rw [normFactorBelief, Real.log_div (factorBelief_pos hf hm a y).ne' (factorZ_pos hf hm a).ne']
  change Real.log (f a y * ∏ v ∈ factorScope G a, m.varToFactor v a (y v)) - _ - _ = _
  rw [Real.log_mul (hf a y).ne' (prod_pos hp).ne', Real.log_prod fun v hv => (hp v hv).ne']
  ring

/-- At a fixed point the log messages into the factors around a variable add up to `d - 1` times
the log belief, plus a constant. -/
theorem sum_log_varToFactor [DecidableEq X] (hf : ∀ a y, 0 < f a y) (hm : PosOn m)
    (h : IsScaledFixedPoint m f) (v : ν) (x : X) :
    ∑ a ∈ incidentFactors G v, Real.log (m.varToFactor v a x) =
      ((incidentFactors G v).card - 1 : ℝ) * Real.log (normVariableBelief m v x) +
        (∑ a ∈ incidentFactors G v, Real.log (edgeZ m v a) - Real.log (variableZ m v)) := by
  have h1 : Real.log (normVariableBelief m v x) =
      ∑ a ∈ incidentFactors G v, Real.log (m.factorToVar a v x) - Real.log (variableZ m v) := by
    rw [normVariableBelief, Real.log_div (variableBelief_pos hm v x).ne' (variableZ_pos hm v).ne',
      variableBelief, Real.log_prod fun a ha => (hm v a (mem_incident.1 ha) x).2.ne']
  have h2 : ∀ a ∈ incidentFactors G v, Real.log (m.varToFactor v a x) =
      Real.log (normVariableBelief m v x) + Real.log (edgeZ m v a) -
        Real.log (m.factorToVar a v x) := by
    intro a ha
    have hi := mem_incident.1 ha
    rw [((isScaledFixedPoint_iff_marginals hf hm).1 h v a hi x).2, edgeBelief,
      Real.log_div (mul_pos (hm v a hi x).1 (hm v a hi x).2).ne' (edgeZ_pos hm hi).ne',
      Real.log_mul (hm v a hi x).1.ne' (hm v a hi x).2.ne']
    ring
  rw [sum_congr rfl h2, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
  linarith

/-- **Value at a fixed point.** The Bethe value of the messages is minus the Bethe free energy of
their normalized beliefs. Both sides sum over assignments of all variables; see
`logZB_eq_local_add` for the constant that separates them from the local sums. -/
theorem logZB_eq_neg_bethe [DecidableEq X] (hf : ∀ a y, 0 < f a y) (hm : PosOn m)
    (h : IsScaledFixedPoint m f) :
    logZB m f = -betheFreeEnergy G (normFactorBelief m f) f (normVariableBelief m) := by
  have hU : ∀ a, factorEnergy (normFactorBelief m f a) (f a) = ∑ v ∈ factorScope G a,
      ∑ x, Real.log (m.varToFactor v a x) * normVariableBelief m v x -
        Real.log (factorZ m f a) := by
    intro a
    have e := sum_mul_sum_coord (factorScope G a) (normFactorBelief m f a)
      fun v x => Real.log (m.varToFactor v a x)
    unfold factorEnergy
    simp only [log_normFactorBelief hf hm, mul_sub, sum_sub_distrib]
    rw [e, ← sum_mul, sum_normFactorBelief hf hm, one_mul]
    congr 1
    refine sum_congr rfl fun v hv => sum_congr rfl fun x _ => ?_
    have := (isScaledFixedPoint_iff_marginals hf hm).1 h v a (mem_scope.1 hv) x
    rw [this.2, ← this.1, factorMarginal]
  have hV : ∀ v, ∑ a ∈ incidentFactors G v,
      ∑ x, Real.log (m.varToFactor v a x) * normVariableBelief m v x =
        -(((incidentFactors G v).card - 1 : ℝ) * variableEntropy (normVariableBelief m v)) +
          (∑ a ∈ incidentFactors G v, Real.log (edgeZ m v a) - Real.log (variableZ m v)) := by
    intro v
    rw [sum_comm]
    simp only [← sum_mul, sum_log_varToFactor hf hm h, add_mul, sum_add_distrib]
    rw [← mul_sum, sum_normVariableBelief hm, mul_one]
    congr 1
    unfold variableEntropy
    rw [mul_neg, neg_neg, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  unfold betheFreeEnergy logZB
  simp only [hU, sum_sub_distrib]
  rw [sum_incidence_comm fun v a =>
    ∑ x, Real.log (m.varToFactor v a x) * normVariableBelief m v x]
  simp only [hV, sum_add_distrib, sum_sub_distrib, sum_neg_distrib]
  ring

/-- The Bethe value with each factor belief summed over assignments of its own scope only. -/
noncomputable def logZBLocal (m : BPMessages ν α G X) (f : α → (ν → X) → ℝ)
    (background : ν → X) : ℝ :=
  ∑ a, Real.log (∑ z : factorScope G a → X,
      factorBelief m f a (extendScope (factorScope G a) z background)) +
    ∑ v, Real.log (variableZ m v) - ∑ v, ∑ a ∈ incidentFactors G v, Real.log (edgeZ m v a)

/-- **The constant between global and local sums.** For scope-local factors the library's sum over
all variables adds `(n - d_a) * log |X|` per factor, whatever the messages are. -/
theorem logZB_eq_local_add (hf : ∀ a y, 0 < f a y) (hl : ScopeLocal G f) (hm : PosOn m)
    (background : ν → X) :
    logZB m f = logZBLocal m f background +
      ∑ a, ((Fintype.card ν : ℝ) - (factorScope G a).card) * Real.log (Fintype.card X) := by
  have h1 : ∀ a, Real.log (factorZ m f a) = Real.log (∑ z : factorScope G a → X,
      factorBelief m f a (extendScope (factorScope G a) z background)) +
        ((Fintype.card ν : ℝ) - (factorScope G a).card) * Real.log (Fintype.card X) := by
    intro a
    have hd : DependsOn (factorScope G a) (factorBelief m f a) := by
      intro y z hyz
      change f a y * ∏ v ∈ factorScope G a, m.varToFactor v a (y v) =
        f a z * ∏ v ∈ factorScope G a, m.varToFactor v a (z v)
      rw [hl a y z hyz]
      congr 1
      exact prod_congr rfl fun v hv => by rw [hyz v hv]
    have hp : 0 < ∑ z : factorScope G a → X,
        factorBelief m f a (extendScope (factorScope G a) z background) :=
      sum_pos (fun z _ => factorBelief_pos hf hm a _) univ_nonempty
    rw [factorZ, sum_dependsOn_scope _ _ hd background,
      Real.log_mul (extensionMultiplicity_pos _).ne' hp.ne', extensionMultiplicity, Real.log_pow,
      Nat.cast_sub (card_le_univ _)]
    ring
  unfold logZB logZBLocal
  simp only [h1, sum_add_distrib]
  ring

/-- The derivative of `b * (log b - c)` along a line, at a positive value. -/
theorem hasDerivAt_mul_log_line {b : ℝ} (hb : 0 < b) (δ c : ℝ) :
    HasDerivAt (fun t : ℝ => (b + t * δ) * (Real.log (b + t * δ) - c))
      (δ * (Real.log b - c) + δ) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => b + t * δ) δ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const δ).const_add b
  have h2 := h1.mul ((h1.log (by simpa using hb.ne')).sub_const c)
  refine h2.congr_deriv ?_
  simp only [zero_mul, add_zero]
  field_simp

/-- **Stationarity in the beliefs.** At the normalized beliefs of a positive fixed point the
marginals match, and the derivative of the Bethe free energy vanishes along every direction that
keeps the beliefs normalized with matching marginals. -/
theorem bethe_stationary_in_beliefs [DecidableEq X] (hf : ∀ a y, 0 < f a y) (hm : PosOn m)
    (h : IsScaledFixedPoint m f) :
    (∀ v a, G.incidence a v = true → ∀ x,
      ∑ y : ν → X with y v = x, normFactorBelief m f a y = normVariableBelief m v x) ∧
    ∀ (δA : α → (ν → X) → ℝ) (δV : ν → X → ℝ), (∀ a, ∑ y, δA a y = 0) → (∀ v, ∑ x, δV v x = 0) →
      (∀ v a, G.incidence a v = true → ∀ x, ∑ y : ν → X with y v = x, δA a y = δV v x) →
      HasDerivAt (fun t : ℝ => betheFreeEnergy G
        (fun a y => normFactorBelief m f a y + t * δA a y) f
        (fun v x => normVariableBelief m v x + t * δV v x)) 0 0 := by
  refine ⟨fun v a hi x => ?_, fun δA δV hA hV hc => ?_⟩
  · have := (isScaledFixedPoint_iff_marginals hf hm).1 h v a hi x
    rw [this.2, ← this.1, factorMarginal]
  have dA : ∀ a, HasDerivAt (fun t : ℝ => factorEnergy
      (fun y => normFactorBelief m f a y + t * δA a y) (f a))
      (∑ v ∈ factorScope G a, ∑ x, Real.log (m.varToFactor v a x) * δV v x) 0 := by
    intro a
    have := HasDerivAt.fun_sum (u := univ) fun y _ =>
      hasDerivAt_mul_log_line (normFactorBelief_pos hf hm a y) (δA a y) (Real.log (f a y))
    refine this.congr_deriv ?_
    have e := sum_mul_sum_coord (factorScope G a) (δA a) fun v x => Real.log (m.varToFactor v a x)
    simp only [log_normFactorBelief hf hm, mul_sub, sum_add_distrib, sum_sub_distrib]
    rw [e, ← sum_mul, hA, zero_mul, sub_zero, add_zero]
    exact sum_congr rfl fun v hv => sum_congr rfl fun x _ => by rw [hc v a (mem_scope.1 hv)]
  have dV : ∀ v, HasDerivAt (fun t : ℝ => variableEntropy
      (fun x => normVariableBelief m v x + t * δV v x))
      (-∑ x, δV v x * Real.log (normVariableBelief m v x)) 0 := by
    intro v
    have := (HasDerivAt.fun_sum (u := univ) fun x _ =>
      hasDerivAt_mul_log_line (normVariableBelief_pos hm v x) (δV v x) 0).fun_neg
    simp only [sub_zero, sum_add_distrib, hV, add_zero] at this
    exact this
  refine ((HasDerivAt.fun_sum (u := univ) fun a _ => dA a).add
    (HasDerivAt.fun_sum (u := univ) fun v _ =>
      (dV v).const_mul ((incidentFactors G v).card - 1 : ℝ))).congr_deriv ?_
  rw [sum_incidence_comm fun v a => ∑ x, Real.log (m.varToFactor v a x) * δV v x,
    ← sum_add_distrib]
  refine sum_eq_zero fun v _ => ?_
  rw [sum_comm]
  simp only [← sum_mul, sum_log_varToFactor hf hm h, add_mul, sum_add_distrib]
  rw [← mul_sum, hV, mul_zero, add_zero, mul_neg, mul_sum, ← sub_eq_add_neg, sub_eq_zero]
  exact sum_congr rfl fun x _ => by ring

end value

/-! ## The triangle -/

section triangle
open BinaryTriangle

private theorem sum_triple (F : (Fin 3 → Bool) → ℝ) :
    ∑ y, F y = ∑ l : Bool, ∑ b : Bool, ∑ r : Bool, F ![l, b, r] := by
  let e : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
    { toFun := fun t => ![t.1, t.2.1, t.2.2]
      invFun := fun y => (y 0, y 1, y 2)
      left_inv := fun _ => rfl
      right_inv := fun y => by funext i; fin_cases i <;> rfl }
  rw [← e.sum_comp F]
  simp only [Fintype.sum_prod_type]
  rfl

/-- The unit messages are positive. -/
theorem unitMessages_posOn : PosOn unitMessages := fun _ _ _ _ => ⟨one_pos, one_pos⟩

/-- The unit messages on the triangle are a positive fixed point of a graph that is not a forest,
so every theorem above applies to it. -/
theorem triangle_hypotheses : ¬ IsAcyclicFactorGraph graph ∧ (∀ a y, 0 < weight a y) ∧
    PosOn unitMessages ∧ IsScaledFixedPoint unitMessages weight :=
  ⟨CycleRotation.triangle_not_acyclic, weight_pos, unitMessages_posOn,
    unitMessages_fixed.isScaledFixedPoint⟩

/-- Spin value of a bit. -/
def spin (x : Bool) : ℝ := if x then 1 else -1

/-- The direction that tilts the two messages between variable `0` and factor `0` by the spin,
the second one with coefficient `c`. -/
def pairDirection (c : ℝ) : BPMessages (Fin 3) (Fin 3) graph Bool where
  varToFactor v a x := if v = 0 ∧ a = 0 then spin x else 0
  factorToVar a v x := if v = 0 ∧ a = 0 then c * spin x else 0

/-- The Bethe value of the triangle along `pairDirection c`, in closed form. -/
theorem triangle_tilt_value (c t : ℝ) :
    logZB (tilt unitMessages (pairDirection c) t) weight =
      Real.log (Real.exp t + Real.exp (-t)) + Real.log (Real.exp (t * c) + Real.exp (-(t * c))) -
        Real.log (Real.exp (t * (1 + c)) + Real.exp (-(t * (1 + c)))) - Real.log 2 := by
  have i00 : graph.incidence 0 0 = true := by decide
  have i01 : graph.incidence 0 1 = true := by decide
  have i02 : graph.incidence 0 2 = false := by decide
  have i10 : graph.incidence 1 0 = false := by decide
  have i11 : graph.incidence 1 1 = true := by decide
  have i12 : graph.incidence 1 2 = true := by decide
  have i20 : graph.incidence 2 0 = true := by decide
  have i21 : graph.incidence 2 1 = false := by decide
  have i22 : graph.incidence 2 2 = true := by decide
  have f0 : factorZ (tilt unitMessages (pairDirection c) t) weight 0 =
      Real.exp t + Real.exp (-t) := by
    simp [factorZ, factorBelief, sum_triple, prod_filter, Fin.prod_univ_three, tilt, unitMessages,
      pairDirection, weight, endpoints, i00, i01, i02, spin]
    ring
  have f1 : factorZ (tilt unitMessages (pairDirection c) t) weight 1 = 2 := by
    simp [factorZ, factorBelief, sum_triple, tilt, unitMessages, pairDirection, weight, endpoints]
    norm_num
  have f2 : factorZ (tilt unitMessages (pairDirection c) t) weight 2 = 2 := by
    simp [factorZ, factorBelief, sum_triple, tilt, unitMessages, pairDirection, weight, endpoints]
    norm_num
  have v0 : variableZ (tilt unitMessages (pairDirection c) t) 0 =
      Real.exp (t * c) + Real.exp (-(t * c)) := by
    simp [variableZ, variableBelief, incidentFactors, prod_filter, Fin.prod_univ_three, tilt,
      unitMessages, pairDirection, i00, i10, i20, spin]
  have v1 : variableZ (tilt unitMessages (pairDirection c) t) 1 = 2 := by
    simp [variableZ, variableBelief, tilt, unitMessages, pairDirection]
  have v2 : variableZ (tilt unitMessages (pairDirection c) t) 2 = 2 := by
    simp [variableZ, variableBelief, tilt, unitMessages, pairDirection]
  have e0 : edgeZ (tilt unitMessages (pairDirection c) t) 0 0 =
      Real.exp (t * (1 + c)) + Real.exp (-(t * (1 + c))) := by
    simp [edgeZ, tilt, unitMessages, pairDirection, spin, ← Real.exp_add]
    ring_nf
  have e1 : ∀ v a, ¬ (v = 0 ∧ a = 0) →
      edgeZ (tilt unitMessages (pairDirection c) t) v a = 2 := by
    intro v a h
    simp [edgeZ, tilt, unitMessages, pairDirection, h]
  simp only [logZB, incidentFactors, sum_filter, Fin.sum_univ_three, f0, f1, f2, v0, v1, v2,
    i00, i01, i02, i10, i11, i12, i20, i21, i22, ite_true, Bool.false_eq_true, ite_false, e0]
  rw [e1 0 2 (by decide), e1 1 0 (by decide), e1 1 1 (by decide), e1 2 1 (by decide),
    e1 2 2 (by decide)]
  ring

/-- The Bethe value at the unit fixed point of the triangle, with the library's global sums. -/
theorem triangle_logZB : logZB unitMessages weight = 0 := by
  have h := triangle_tilt_value 0 0
  have e : tilt unitMessages (pairDirection 0) 0 = unitMessages := by
    simp [tilt, unitMessages]
  rw [e] at h
  rw [h]; norm_num

/-- **Stationary is not extremal.** On the triangle the Bethe value has a strict maximum at the
unit fixed point along one direction and a strict minimum along another. -/
theorem triangle_saddle {t : ℝ} (ht : t ≠ 0) :
    logZB (tilt unitMessages (pairDirection 1) t) weight < logZB unitMessages weight ∧
      logZB unitMessages weight < logZB (tilt unitMessages (pairDirection (-1)) t) weight := by
  have ha := Real.exp_pos t
  have hb := Real.exp_pos (-t)
  have hab : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have hne : Real.exp t ≠ Real.exp (-t) := fun h => ht (by have := Real.exp_injective h; linarith)
  have hsq : 0 < (Real.exp t - Real.exp (-t)) ^ 2 := by
    have := sub_ne_zero.2 hne
    positivity
  have h2 : Real.exp (t * (1 + 1)) = Real.exp t ^ 2 := by rw [← Real.exp_natCast_mul]; ring_nf
  have h3 : Real.exp (-(t * (1 + 1))) = Real.exp (-t) ^ 2 := by
    rw [← Real.exp_natCast_mul]; ring_nf
  have hl : ∀ {x : ℝ}, 0 < x → Real.log x + Real.log x = Real.log (x ^ 2) := fun _ => by
    rw [Real.log_pow]; push_cast; ring
  have hs : 0 < Real.exp t + Real.exp (-t) := by positivity
  rw [triangle_logZB, triangle_tilt_value, triangle_tilt_value]
  constructor
  · rw [mul_one, h2, h3, hl hs, sub_sub, ← Real.log_mul (by positivity) two_ne_zero, sub_neg]
    exact Real.log_lt_log (by positivity) (by nlinarith)
  · have e : t * (1 + -1) = 0 := by ring
    rw [e, neg_zero, Real.exp_zero, mul_neg_one, neg_neg, add_comm (Real.exp (-t)), hl hs,
      one_add_one_eq_two, sub_sub, ← Real.log_mul two_ne_zero two_ne_zero, sub_pos]
    exact Real.log_lt_log (by norm_num) (by nlinarith)

/-- The error bound on the triangle: here both the degree sum and `4 |E|` equal `24`. By
`triangle_saddle` the left side is nonzero for every `t ≠ 0`. -/
theorem triangle_error_bound (t : ℝ) :
    |logZB (tilt unitMessages (pairDirection 1) t) weight - logZB unitMessages weight| ≤
      12 * t ^ 2 := by
  have hs : ∀ x, t * spin x ∈ Set.Icc (-|t|) |t| := fun x => by
    have h1 := neg_abs_le t
    have h2 := le_abs_self t
    cases x <;> simp only [spin, ite_true, Bool.false_eq_true, ite_false] <;>
      constructor <;> linarith
  have hz : (0 : ℝ) ∈ Set.Icc (-|t|) |t| := ⟨by simp, abs_nonneg t⟩
  have key : ∀ {s : ℝ}, s ∈ Set.Icc (-|t|) |t| →
      1 * Real.exp s ∈ Set.Icc (Real.exp (-|t|) * 1) (Real.exp |t| * 1) := fun h => by
    rw [one_mul, mul_one, mul_one]
    exact ⟨Real.exp_le_exp.2 h.1, Real.exp_le_exp.2 h.2⟩
  have h := abs_logZB_sub_le weight_pos unitMessages_posOn unitMessages_fixed.isScaledFixedPoint
    (m' := tilt unitMessages (pairDirection 1) t) (ε := |t|) (fun v a _ x => by
      refine ⟨key ?_, key ?_⟩ <;> simp only [pairDirection] <;> split_ifs
      · exact hs x
      · rw [mul_zero]; exact hz
      · rw [one_mul]; exact hs x
      · rw [mul_zero]; exact hz)
  have h1 : degreeSquares graph = 24 := by decide
  have h2 : edgeCount graph = 6 := by decide
  rw [h1, h2, sq_abs] at h
  norm_num at h
  linarith

/-- Each triangle weight only reads the two endpoints of its edge. -/
theorem weight_scopeLocal : ScopeLocal graph weight := by
  intro a y z h
  have h1 : y (endpoints a).1 = z (endpoints a).1 := h _ (by simp [factorScope, graph])
  have h2 : y (endpoints a).2 = z (endpoints a).2 := h _ (by simp [factorScope, graph])
  simp only [weight, h1, h2]

/-- **The Bethe value is not the exact `log Z`.** On the triangle the value with local sums is
`log (1 / 8)`, while the exact partition function is `7 / 54`. -/
theorem triangle_bethe_ne_exact (background : Fin 3 → Bool) :
    logZBLocal unitMessages weight background = Real.log (1 / 8) ∧
      logZBLocal unitMessages weight background < Real.log (∑ y, joint y) := by
  have h := logZB_eq_local_add weight_pos weight_scopeLocal unitMessages_posOn background
  have hc : ∀ a, (factorScope graph a).card = 2 := by decide
  have h8 : Real.log (1 / 8) = -(3 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  simp only [triangle_logZB, hc, Fintype.card_fin, Fintype.card_bool, sum_const, card_univ,
    nsmul_eq_mul] at h
  have hv : logZBLocal unitMessages weight background = Real.log (1 / 8) := by
    rw [h8]; push_cast at h; linarith
  rw [hv, partition_eq]
  exact ⟨rfl, Real.log_lt_log (by norm_num) (by norm_num)⟩

/-- A change of the factor beliefs of the triangle that keeps every one-variable marginal: on factor
`0` the product of the spins at its two ends, and zero on the other factors. -/
def spinPair (a : Fin 3) (y : Fin 3 → Bool) : ℝ := if a = 0 then spin (y 0) * spin (y 1) else 0

/-- **A nonzero direction for the stationarity in the beliefs.** The direction `spinPair` with
unchanged variable beliefs is nonzero and meets the constraints of `bethe_stationary_in_beliefs`, so
the Bethe free energy of the triangle has derivative zero along it. -/
theorem triangle_belief_direction : spinPair ≠ 0 ∧ (∀ a, ∑ y, spinPair a y = 0) ∧
    (∀ v a, graph.incidence a v = true → ∀ x, ∑ y : Fin 3 → Bool with y v = x, spinPair a y = 0) ∧
    HasDerivAt (fun t : ℝ => betheFreeEnergy graph
      (fun a y => normFactorBelief unitMessages weight a y + t * spinPair a y) weight
      (normVariableBelief unitMessages)) 0 0 := by
  have h1 : ∀ a, ∑ y, spinPair a y = 0 := fun a => by
    fin_cases a <;> simp [spinPair, sum_triple, spin]
  have h2 : ∀ v a, graph.incidence a v = true → ∀ x,
      ∑ y : Fin 3 → Bool with y v = x, spinPair a y = 0 := fun v a hi x => by
    rw [sum_filter, sum_triple]
    fin_cases a
    · fin_cases v
      · cases x <;> simp [spinPair, spin]
      · cases x <;> simp [spinPair, spin]
      · exact absurd hi (by decide)
    · simp [spinPair]
    · simp [spinPair]
  refine ⟨fun h => ?_, h1, h2, ?_⟩
  · simpa [spinPair, spin] using congrFun (congrFun h 0) fun _ => true
  · simpa using (bethe_stationary_in_beliefs weight_pos unitMessages_posOn
      unitMessages_fixed.isScaledFixedPoint).2 spinPair (fun _ _ => 0) h1 (fun _ => by simp) h2

end triangle

end SKEFTHawking.BeliefPropagation.BetheStationary
