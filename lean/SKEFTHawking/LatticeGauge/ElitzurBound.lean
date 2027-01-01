import SKEFTHawking.LatticeGauge.LinkAverageBound

/-!
# A quantitative Elitzur bound

Let a transformation preserve the reference measure, reverse the sign of an observable `O` with
`|O| ≤ 1`, and change the log-weight `S` by at most `B`. Then the normalized average of `O` with
weight `exp S` is at most `tanh (B / 2)` in absolute value (`abs_integral_tilted_le_tanh`), and this
constant is attained by one variable with values `±1` (`tanh_bound_attained`).

For a lattice gauge law take a gauge transformation at one site `x`. The gauge-invariant part of the
log-weight does not change, and a source term changes only on the links that touch `x`. There are at
most `2 d` of them, so with a source of size `h` per link the average is at most `tanh (2 d h)`, for
every volume, every gauge-invariant weight and every coupling (`abs_integral_le_of_site_source`). It
tends to zero with the source, uniformly in the volume (`su2_link_mean_uniform`).

For an involution given by left multiplication in a compact group, and for continuous `S` and `O`,
the first bound is the case `n = 1` of `CoarseWilson.paired_bound`, since
`CoarseWilson.bias B = tanh (B / 2)` (`bias_eq_tanh`). The proof here needs neither the involution
nor the group.

## Scope

The observable must be bounded and must change sign under a transformation that preserves the
reference measure. Here this measure is a product of probability measures that are invariant under
left and right multiplication, as for a compact group. The lattice is finite and periodic. The bound
says nothing about gauge-invariant observables. The result is standard (S. Elitzur, Phys. Rev. D 12
(1975) 3978), and no novelty is claimed.

Further limits:

* Only observables that change sign are covered, not those that pick up another phase.
* The weight `exp S` is real and positive.
* Equality is shown for the general constant `tanh (B / 2)`, not for the lattice constant
  `tanh (2 d h)`.
* Global symmetries and centre symmetries are not addressed.
-/

open MeasureTheory

noncomputable section

namespace SKEFTHawking.LatticeGauge.ElitzurBound

open GaussianField (FinLatticeSites)

/-! ## The general bound -/

/-- The signed mean of `CoarseWilson` is a hyperbolic tangent at half the argument. -/
theorem bias_eq_tanh (t : ℝ) : CoarseWilson.bias t = Real.tanh (t / 2) := by
  have h : Real.exp t = Real.exp (t / 2) ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves]
  have hp := Real.exp_pos (t / 2)
  rw [CoarseWilson.bias, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, h]
  field_simp

private theorem abs_exp_sub_le {a b B : ℝ} (h : |a - b| ≤ B) :
    |Real.exp a - Real.exp b| ≤ Real.tanh (B / 2) * (Real.exp a + Real.exp b) := by
  have ha := Real.exp_pos a
  have hb := Real.exp_pos b
  have he : Real.exp a - Real.exp b =
      CoarseWilson.bias (a - b) * (Real.exp a + Real.exp b) := by
    rw [CoarseWilson.bias, Real.exp_sub]
    field_simp
  rw [he, abs_mul, abs_of_pos (add_pos ha hb), ← bias_eq_tanh]
  exact mul_le_mul_of_nonneg_right (CoarseWilson.abs_bias h) (add_pos ha hb).le

/-- **Quantitative Elitzur bound.** Let `T` preserve the measure `μ`, let `|O| ≤ 1` and
`O (T x) = -O x`, and let `T` change the log-weight `S` by at most `B`. Then the normalized average
of `O` with weight `exp S` is at most `tanh (B / 2)` in absolute value. `T` need not be an
involution. If `exp S` is not integrable the normalized law is zero by convention. -/
theorem abs_integral_tilted_le_tanh {α : Type*} [MeasurableSpace α] {μ : Measure α} [NeZero μ]
    {T : α → α} (hT : MeasurePreserving T μ μ) {S O : α → ℝ} {B : ℝ} (hO : ∀ x, |O x| ≤ 1)
    (odd : ∀ x, O (T x) = -O x) (diff : ∀ x, |S (T x) - S x| ≤ B) :
    |∫ x, O x ∂μ.tilted S| ≤ Real.tanh (B / 2) := by
  obtain ⟨x₀⟩ : Nonempty α := μ.nonempty_of_neZero
  have hB : 0 ≤ B := (abs_nonneg _).trans (diff x₀)
  have hth : 0 ≤ Real.tanh (B / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (by positivity)) (Real.cosh_pos _).le
  by_cases hS : Integrable (fun x ↦ Real.exp (S x)) μ
  swap
  · rw [tilted_of_not_integrable hS]
    simpa using hth
  by_cases hi : Integrable (fun x ↦ Real.exp (S x) * O x) μ
  swap
  · have hZ : (∫ x, Real.exp (S x) ∂μ) ≠ 0 := (integral_exp_pos hS).ne'
    rw [integral_tilted, integral_undef]
    · simpa using hth
    · intro h
      refine hi ((h.const_mul (∫ x, Real.exp (S x) ∂μ)).congr (ae_of_all _ fun x ↦ ?_))
      simp only [smul_eq_mul]
      field_simp
  have hmap {f : α → ℝ} (hf : Integrable f μ) : ∫ x, f (T x) ∂μ = ∫ x, f x ∂μ := by
    have h := integral_map hT.aemeasurable (f := f) (by rw [hT.map_eq]; exact hf.1)
    rw [hT.map_eq] at h
    exact h.symm
  have hS' : Integrable (fun x ↦ Real.exp (S (T x))) μ := hT.integrable_comp_of_integrable hS
  have hi' : Integrable (fun x ↦ Real.exp (S (T x)) * O (T x)) μ :=
    hT.integrable_comp_of_integrable hi
  have hZ := integral_exp_pos hS
  have hsum : 2 * ∫ x, Real.exp (S x) * O x ∂μ =
      ∫ x, (Real.exp (S x) * O x + Real.exp (S (T x)) * O (T x)) ∂μ := by
    rw [integral_add hi hi', hmap hi, two_mul]
  have hbd : ‖∫ x, (Real.exp (S x) * O x + Real.exp (S (T x)) * O (T x)) ∂μ‖ ≤
      ∫ x, Real.tanh (B / 2) * (Real.exp (S (T x)) + Real.exp (S x)) ∂μ := by
    refine norm_integral_le_of_norm_le ((hS'.add hS).const_mul _) (ae_of_all _ fun x ↦ ?_)
    rw [odd, Real.norm_eq_abs, show Real.exp (S x) * O x + Real.exp (S (T x)) * -O x =
      -((Real.exp (S (T x)) - Real.exp (S x)) * O x) by ring, abs_neg, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hO x)).trans (abs_exp_sub_le (diff x))
  rw [integral_const_mul, integral_add hS' hS, hmap hS, ← hsum, Real.norm_eq_abs, abs_mul,
    abs_two] at hbd
  have he : ∫ x, O x ∂μ.tilted S =
      (∫ x, Real.exp (S x) * O x ∂μ) / ∫ x, Real.exp (S x) ∂μ := by
    rw [integral_tilted, ← integral_div]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [smul_eq_mul]; ring)
  rw [he, abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  linarith

/-- The value `±1` of a two-valued variable. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- **The constant is attained**, for every `B ≥ 0`, by one variable with values `±1` in the field
`B / 2`. The sign flip preserves the counting measure, changes the sign of the variable and changes
the log-weight by exactly `B`, and the average is `tanh (B / 2)`. -/
theorem tanh_bound_attained {B : ℝ} (hB : 0 ≤ B) :
    MeasurePreserving not (Measure.count : Measure Bool) Measure.count ∧
      (∀ b, |sign b| ≤ 1) ∧ (∀ b, sign (!b) = -sign b) ∧
      (∀ b, |B / 2 * sign (!b) - B / 2 * sign b| = B) ∧
      ∫ b, sign b ∂(Measure.count : Measure Bool).tilted (fun b ↦ B / 2 * sign b) =
        Real.tanh (B / 2) := by
  refine ⟨⟨measurable_of_finite _, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine Measure.ext_iff_singleton.mpr fun b ↦ ?_
    have hb : not ⁻¹' {b} = {!b} := by ext c; cases b <;> cases c <;> simp
    rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton b), hb,
      Measure.count_singleton, Measure.count_singleton]
  · rintro (_ | _) <;> simp [sign]
  · rintro (_ | _) <;> simp [sign]
  · rintro (_ | _)
    · simp only [sign, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
      rw [show B / 2 * 1 - B / 2 * -1 = B by ring, abs_of_nonneg hB]
    · simp only [sign, Bool.not_true, ite_true, Bool.false_eq_true, ite_false]
      rw [show B / 2 * -1 - B / 2 * 1 = -B by ring, abs_neg, abs_of_nonneg hB]
  · rw [integral_tilted, integral_count, integral_count, Fintype.sum_bool, Fintype.sum_bool,
      Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    simp only [sign, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg, smul_eq_mul]
    have h1 := Real.exp_pos (B / 2)
    have h2 := Real.exp_pos (-(B / 2))
    field_simp
    ring

/-! ## A gauge transformation at one site -/

section Site

variable {G : Type*} [Group G] {d N : ℕ}

/-- The gauge transformation equal to `g` at the site `x` and to one at all other sites. -/
def siteGauge (x : FinLatticeSites d N) (g : G) : GaugeTransform G d N :=
  fun y ↦ if y = x then g else 1

/-- The transformation at `x` does not change a link that does not touch `x`. -/
theorem siteGauge_apply_of_ne {x : FinLatticeSites d N} (g : G) (U : LatticeLink d N → G)
    {l : LatticeLink d N} (h : ¬ (l.site = x ∨ l.target = x)) :
    gaugeTransformConnection (siteGauge x g) U l = U l := by
  rw [not_or] at h
  simp [gaugeTransformConnection, siteGauge, h.1, h.2]

/-- At most `2 d` links touch a given site. -/
theorem card_touching_le [Fintype (LatticeLink d N)] (x : FinLatticeSites d N) :
    (Finset.univ.filter fun l : LatticeLink d N ↦ l.site = x ∨ l.target = x).card ≤ 2 * d := by
  rw [Finset.filter_or, two_mul]
  refine (Finset.card_union_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.card_le_card_of_injOn (t := Finset.univ) LatticeLink.dir
      (fun _ _ ↦ Finset.mem_univ _) fun l hl k hk h ↦ ?_).trans_eq (Finset.card_fin d)
    have hl' := (Finset.mem_filter.mp hl).2
    have hk' := (Finset.mem_filter.mp hk).2
    cases l; cases k
    simp_all
  · refine (Finset.card_le_card_of_injOn (t := Finset.univ) LatticeLink.dir
      (fun _ _ ↦ Finset.mem_univ _) fun l hl k hk h ↦ ?_).trans_eq (Finset.card_fin d)
    have hl' := (Finset.mem_filter.mp hl).2
    have hk' := (Finset.mem_filter.mp hk).2
    obtain ⟨y, a⟩ := l
    obtain ⟨z, b⟩ := k
    obtain rfl : a = b := h
    obtain rfl : y = z := siteShift_injective a (hl'.trans hk'.symm)
    rfl

variable [MeasurableSpace G] [MeasurableMul G] [Fintype (LatticeLink d N)]

/-- Gauge transformations preserve a product of probability measures that are invariant under left
and right multiplication. -/
theorem measurePreserving_gaugeTransform (ν : Measure G) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (g : GaugeTransform G d N) :
    MeasurePreserving (α := LatticeLink d N → G) (β := LatticeLink d N → G)
      (fun U ↦ gaugeTransformConnection g U)
      (Measure.pi fun _ ↦ ν) (Measure.pi fun _ ↦ ν) :=
  measurePreserving_pi (fun _ ↦ ν) (fun _ ↦ ν) fun l : LatticeLink d N ↦
    (measurePreserving_mul_right ν (g l.target)⁻¹).comp (measurePreserving_mul_left ν (g l.site))

/-- **Elitzur bound for a lattice gauge law with a source**, uniform in the volume. The log-weight
is `A U + Σ_l J_l (U_l)`, where `A` is invariant under the gauge transformation `g` at the site `x`
and the source `J_l` is at most `h` in absolute value on the links that touch `x`. The other source
terms are arbitrary. An observable with `|O| ≤ 1` that changes sign under the transformation has an
average of absolute value at most `tanh (2 d h)`. -/
theorem abs_integral_le_of_site_source {ν : Measure G} [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (x : FinLatticeSites d N) (g : G)
    {A : (LatticeLink d N → G) → ℝ}
    (hA : ∀ U, A (gaugeTransformConnection (siteGauge x g) U) = A U)
    {J : LatticeLink d N → G → ℝ} {h : ℝ}
    (hJ : ∀ l, l.site = x ∨ l.target = x → ∀ u, |J l u| ≤ h)
    {O : (LatticeLink d N → G) → ℝ} (hO : ∀ U, |O U| ≤ 1)
    (odd : ∀ U, O (gaugeTransformConnection (siteGauge x g) U) = -O U) :
    |∫ U, O U ∂(Measure.pi fun _ : LatticeLink d N ↦ ν).tilted
      (fun U ↦ A U + ∑ l, J l (U l))| ≤ Real.tanh (2 * d * h) := by
  have key := abs_integral_tilted_le_tanh (B := 2 * d * (2 * h))
    (μ := Measure.pi fun _ : LatticeLink d N ↦ ν)
    (measurePreserving_gaugeTransform ν (siteGauge x g)) (S := fun U ↦ A U + ∑ l, J l (U l))
    hO odd fun U ↦ ?_
  · rwa [show 2 * (d : ℝ) * (2 * h) / 2 = 2 * d * h by ring] at key
  let V : LatticeLink d N → G := gaugeTransformConnection (siteGauge x g) U
  let s := Finset.univ.filter fun l : LatticeLink d N ↦ l.site = x ∨ l.target = x
  change |A V + ∑ l, J l (V l) - (A U + ∑ l, J l (U l))| ≤ _
  rw [show A V = A U from hA U, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
    ← Finset.sum_subset (Finset.subset_univ s) fun l _ hl ↦ by
      rw [show V l = U l from siteGauge_apply_of_ne g U fun h ↦
        hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), sub_self]]
  have hs : ∑ l ∈ s, |J l (V l) - J l (U l)| ≤ s.card * (2 * h) := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun l hl ↦ ?_
    have hl' := (Finset.mem_filter.mp hl).2
    exact (abs_sub _ _).trans (by linarith [hJ l hl' (V l), hJ l hl' (U l)])
  refine (Finset.abs_sum_le_sum_abs _ _).trans (hs.trans ?_)
  rcases s.eq_empty_or_nonempty with he | ⟨l, hl⟩
  · rcases Nat.eq_zero_or_pos d with hd | hd
    · simp [he, hd]
    · have hm : (⟨x, ⟨0, hd⟩⟩ : LatticeLink d N) ∈ s :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
      rw [he] at hm
      exact absurd hm (Finset.notMem_empty _)
  · have hh : 0 ≤ h := (abs_nonneg _).trans (hJ l (Finset.mem_filter.mp hl).2 1)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_touching_le x) (by positivity)

end Site

/-! ## The SU(2) Wilson law in an external field -/

section SU2

open CoarseWilson LinkAverage
open SKEFTHawking.ADW.FiniteGrassmannCoframe (SU2 minusIdentitySU2)
open SKEFTHawking.ADW.FiniteGrassmannDiracBerezin (su2Haar)

variable {L : ℕ} [NeZero L]

/-- The Wilson cost is gauge invariant. -/
theorem cost_gaugeTransform (βh βv : ℝ) (g : GaugeTransform SU2 3 L) (U : Field L) :
    FiniteRarity.cost βh βv (gaugeTransformConnection g U) = FiniteRarity.cost βh βv U := by
  have h (p : LatticePlaquette 3 L) :
      (plaquetteHolonomy (G := SU2) (gaugeTransformConnection g U) p).val.trace =
        (plaquetteHolonomy (G := SU2) U p).val.trace := by
    refine (congrArg (fun q : SU2 ↦ q.val.trace) (holonomy_gauge_covariant g U p)).trans ?_
    change (((g p.site).val * (plaquetteHolonomy (G := SU2) U p).val) *
      ((g p.site)⁻¹).val).trace = _
    rw [Matrix.trace_mul_comm, ← mul_assoc,
      show ((g p.site)⁻¹).val * (g p.site).val = 1 from
        congrArg Subtype.val (inv_mul_cancel (g p.site)), one_mul]
  simp only [FiniteRarity.cost, h]

omit [NeZero L] in
private theorem halfTrace_neg_gauge (hL : 2 ≤ L) (l : LatticeLink 3 L) (U : Field L) :
    halfTrace (gaugeTransformConnection (siteGauge l.site minusIdentitySU2) U l) =
      -halfTrace (U l) := by
  have ht : l.target ≠ l.site := fun h ↦ by
    have h1 := congrFun h l.dir
    have : Fact (1 < L) := ⟨hL⟩
    simp [LatticeLink.target, siteShift] at h1
  have he : gaugeTransformConnection (siteGauge l.site minusIdentitySU2) U l =
      minusIdentitySU2 * U l := by
    simp [gaugeTransformConnection, siteGauge, ht]
  rw [he]
  change (((-1 : Matrix (Fin 2) (Fin 2) ℂ) * (U l).val).trace).re / 2 = _
  simp [halfTrace, neg_div]

variable [Fintype (LatticeLink 3 L)]

/-- The anisotropic SU(2) Wilson law of `CoarseWilson.gaugeLaw` with the additional source
`h Σ_l Re tr U_l / 2`, which breaks the gauge symmetry. -/
def sourceLaw (L : ℕ) [NeZero L] [Fintype (LatticeLink 3 L)] (βh βv h : ℝ) : Measure (Field L) :=
  (Measure.pi fun _ : LatticeLink 3 L ↦ su2Haar).tilted
    fun U ↦ -FiniteRarity.cost βh βv U + ∑ l, h * halfTrace (U l)

/-- Without the source the law is the Wilson law. -/
theorem sourceLaw_zero (βh βv : ℝ) : sourceLaw L βh βv 0 = gaugeLaw L βh βv := by
  simp [sourceLaw, gaugeLaw]

/-- The law with a source is a probability measure. -/
instance sourceLaw_probability (βh βv h : ℝ) : IsProbabilityMeasure (sourceLaw L βh βv h) := by
  have hc : Continuous fun U : Field L ↦ -FiniteRarity.cost βh βv U + ∑ l, h * halfTrace (U l) := by
    have hch : Continuous FiniteRarity.chord :=
      ADW.QuaternionSU2Sphere.sphereHomeomorphSU2.symm.continuous.dist continuous_const
    have hh := continuous_halfTrace
    simp only [FiniteRarity.cost, FiniteRarity.trace_deficit, plaquetteHolonomy]
    fun_prop
  exact isProbabilityMeasure_tilted ((Real.continuous_exp.comp hc).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))

/-- **The average of one link in a source of size `h`** is at most `tanh (6 |h|)`, in every box with
at least two sites per direction and at every coupling. For `h = 0` it is zero. -/
theorem abs_su2_link_mean_le (hL : 2 ≤ L) (βh βv h : ℝ) (l : LatticeLink 3 L) :
    |∫ U, halfTrace (U l) ∂sourceLaw L βh βv h| ≤ Real.tanh (6 * |h|) := by
  have := LinkAverage.su2Haar_isHaar
  have := LinkAverage.su2Haar_rightInvariant
  have key := abs_integral_le_of_site_source (ν := su2Haar) l.site minusIdentitySU2
    (A := fun U ↦ -FiniteRarity.cost βh βv U) (J := fun _ u ↦ h * halfTrace u) (h := |h|)
    (O := fun U ↦ halfTrace (U l))
    (fun U ↦ congrArg Neg.neg (cost_gaugeTransform βh βv _ U))
    (fun _ _ u ↦ by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg h) (abs_halfTrace_le u))
    (fun U ↦ abs_halfTrace_le (U l)) (halfTrace_neg_gauge hL l)
  rwa [show 2 * ((3 : ℕ) : ℝ) * |h| = 6 * |h| by push_cast; ring] at key

end SU2

/-- **The link average tends to zero with the source, uniformly in the volume and the couplings.**
The threshold `δ` for the source depends on `ε` only. -/
theorem su2_link_mean_uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h : ℝ, |h| < δ → ∀ (L : ℕ) [NeZero L] [Fintype (LatticeLink 3 L)], 2 ≤ L →
      ∀ (βh βv : ℝ) (l : LatticeLink 3 L),
        |∫ U, LinkAverage.halfTrace (U l) ∂sourceLaw L βh βv h| < ε := by
  have hc : Filter.Tendsto (fun t : ℝ ↦ Real.tanh (6 * |t|)) (nhds 0) (nhds 0) := by
    have : Continuous fun t : ℝ ↦ Real.tanh (6 * |t|) := by
      simp only [Real.tanh_eq_sinh_div_cosh]
      fun_prop (disch := intro; exact (Real.cosh_pos _).ne')
    simpa using this.tendsto 0
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp (hc.eventually (gt_mem_nhds hε))
  exact ⟨δ, hδ, fun h hh L _ _ hL βh βv l ↦
    (abs_su2_link_mean_le hL βh βv h l).trans_lt (hb (by simpa using hh))⟩

end SKEFTHawking.LatticeGauge.ElitzurBound
