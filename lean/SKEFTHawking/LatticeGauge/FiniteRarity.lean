import SKEFTHawking.ADW.QuaternionSU2Haar
import SKEFTHawking.LatticeGauge.GaugeField.Connection

/-!
# Finite three-dimensional rarity estimates

Count distinct horizontal witnesses on the periodic lattice and bound the cost of a plaquette
on a quaternion cap. Apply the Gibbs ratio to the finite tilted product Haar law. The powered
chessboard inequality remains a hypothesis. Wilson reflection positivity and dissemination
are separate obligations.
-/

open MeasureTheory Metric Set
open SKEFTHawking.ADW FiniteGrassmannCoframe FiniteGrassmannDiracBerezin
open SKEFTHawking.ADW.QuaternionSU2Sphere

noncomputable section

namespace SKEFTHawking.LatticeGauge.FiniteRarity

open GaussianField

variable {L : ℕ} [NeZero L]

/-- A horizontal face can witness the cube at its anchor and the one immediately below. -/
theorem face_count (B : Finset (FinLatticeSites 3 L))
    (h : ∀ x, x ∈ B ∨ siteShift 3 L x 2 ∈ B) : L ^ 3 ≤ 2 * B.card := by
  classical
  let top := fun x : FinLatticeSites 3 L ↦ siteShift 3 L x 2
  let T := Finset.univ.filter fun x ↦ top x ∈ B
  have cover : Finset.univ ⊆ B ∪ T := fun x _ ↦
    Finset.mem_union.mpr ((h x).imp_right fun hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  have inj : T.card ≤ B.card := Finset.card_le_card_of_injOn top
    (fun _ hx ↦ (Finset.mem_filter.mp hx).2) (siteShift_injective 2).injOn
  have total : (Finset.univ : Finset (FinLatticeSites 3 L)).card = L ^ 3 := by
    simp [FinLatticeSites, ZMod.card]
  rw [← total, two_mul]
  exact (Finset.card_le_card cover).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left inj _))

/-- Sum of horizontal deficits when every cube has a bad bottom or top face. -/
theorem horizontal_lower (D : LatticePlaquette 3 L → ℝ) (hn : ∀ p, 0 ≤ D p)
    {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ x, ε ≤ D ⟨x, 0, 1, by decide⟩ ∨ ε ≤ D ⟨siteShift 3 L x 2, 0, 1, by decide⟩) :
    ε * L ^ 3 / 2 ≤ ∑ x, D ⟨x, 0, 1, by decide⟩ := by
  classical
  let d := fun x ↦ D ⟨x, 0, 1, by decide⟩
  let B := Finset.univ.filter fun x ↦ ε ≤ d x
  have count : (L : ℝ) ^ 3 ≤ 2 * B.card := by
    exact_mod_cast face_count B (by simpa [B, d] using h)
  calc
    _ ≤ B.card * ε := by linarith [mul_le_mul_of_nonneg_left count he]
    _ = ∑ _x ∈ B, ε := by simp
    _ ≤ ∑ x ∈ B, d x := Finset.sum_le_sum fun _ hx ↦ (Finset.mem_filter.mp hx).2
    _ ≤ ∑ x, d x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ ↦ hn _

/-- Chordal distance from the unit quaternion. -/
def chord (g : SU2) : ℝ := dist (sphereOfSU2 g) (sphereOfSU2 1)

theorem chord_translate (g h : SU2) :
    dist (sphereOfSU2 (g * h)) (sphereOfSU2 g) = chord h := by
  have act (k : SU2) : sphereOfSU2 (g * k) = leftOnSphere g (sphereOfSU2 k) := by
    apply sphereHomeomorphSU2.injective
    rw [sphereHomeomorphSU2_left]
    change sphereHomeomorphSU2 (sphereHomeomorphSU2.symm _) =
      g * sphereHomeomorphSU2 (sphereHomeomorphSU2.symm _)
    simp
  rw [act h, show sphereOfSU2 g = leftOnSphere g (sphereOfSU2 1) by simpa using act 1]
  exact (leftIsometry g).dist_map _ _

theorem chord_mul (g h : SU2) : chord (g * h) ≤ chord g + chord h := by
  simpa only [chord_translate, chord, add_comm] using
    dist_triangle (sphereOfSU2 (g * h)) (sphereOfSU2 g) (sphereOfSU2 1)

theorem chord_inv (g : SU2) : chord g⁻¹ = chord g := by
  rw [← chord_translate g g⁻¹, mul_inv_cancel, dist_comm]
  rfl

/-- The unnormalized real trace deficit is the squared chord. -/
theorem trace_deficit (g : SU2) :
    2 - (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re = chord g ^ 2 := by
  have ht : (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re = 2 * coordinates g 0 := by
    calc
      _ = (Matrix.trace (realBlock (coordinates g))).re := by rw [block_coordinates]
      _ = _ := by
        simp [Matrix.trace, Fin.sum_univ_two, FiniteDiracQuaternionSpecialization.quaternionBlock]
        ring
  rw [ht, chord, Subtype.dist_eq, dist_eq_norm_sub, PiLp.norm_sq_eq_of_L2]
  have hu := unit_coordinates g
  unfold FiniteDiracQuaternionSpecialization.UnitQuaternion at hu
  simp [sphereOfSU2, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, coordinates] at hu ⊢
  linarith

omit [NeZero L] in
/-- Cost control for the actual oriented boundary, including both inverse links. -/
theorem plaquette_cap (U : GaugeConnection SU2 3 L) (p : LatticePlaquette 3 L)
    {a : ℝ} (h : ∀ l, chord (U l) < a) :
    2 - (Matrix.trace (plaquetteHolonomy (G := SU2) U p).val).re ≤ 16 * a ^ 2 := by
  rw [trace_deficit]
  let u := fun i ↦ U (p.boundaryLinks i)
  have hu (i) : chord (u i) < a := h _
  have hd : chord (plaquetteHolonomy U p) ≤ 4 * a := by
    change chord (u 0 * u 1 * (u 2)⁻¹ * (u 3)⁻¹) ≤ _
    linarith [chord_mul (u 0 * u 1 * (u 2)⁻¹) (u 3)⁻¹, chord_mul (u 0 * u 1) (u 2)⁻¹,
      chord_mul (u 0) (u 1), chord_inv (u 2), chord_inv (u 3), hu 0, hu 1, hu 2, hu 3]
  exact (pow_le_pow_left₀ (show 0 ≤ chord _ from dist_nonneg) hd 2).trans_eq (by ring)

/-- Normalizing the Euclidean sphere bound cancels the volume of the ambient unit ball. -/
theorem sphere_cap {a : ℝ} (ha : 0 < a) (ha' : a ≤ 2) (x : UnitSphere) :
    (a / 4) ^ 4 ≤ normalizedSphere.real (ball x a) := by
  let μ := (volume : Measure Coordinates).toSphere
  have hp : 0 < μ.real univ := ENNReal.toReal_pos
    (fun h ↦ (Measure.toSphere_ne_zero volume) (Measure.measure_univ_eq_zero.mp h))
    (measure_ne_top _ _)
  rw [normalizedSphere, measureReal_ennreal_smul_apply, ENNReal.toReal_inv]
  change _ ≤ (μ.real univ)⁻¹ * μ.real (ball x a)
  rw [le_inv_mul_iff₀ hp]
  have hd : Module.finrank ℝ Coordinates = 4 := by simp [Coordinates]
  have hc : (Measure.toSphereBallBound 4 a : ℝ) = 4 * (a / 4) ^ 4 := by
    unfold Measure.toSphereBallBound
    simp [ha, min_eq_left (show a.toNNReal ≤ 2 by exact_mod_cast Real.toNNReal_le_toNNReal ha'),
      Real.coe_toNNReal _ ha.le]
  have hb := Measure.toSphereBallBound_mul_measureReal_unitBall_le_toSphere_ball volume ha x
  rw [hd, hc] at hb
  dsimp [μ]
  rw [Measure.toSphere_real_apply_univ, hd]
  push_cast
  exact le_trans (by apply le_of_eq; ring) hb

/-- Haar probability of a chordal identity cap in genuine SU(2). -/
theorem haar_cap {a : ℝ} (ha : 0 < a) (ha' : a ≤ 2) :
    (a / 4) ^ 4 ≤ su2Haar.real {g | chord g < a} := by
  have hm : MeasurableSet {g | chord g < a} :=
    sphereHomeomorphSU2.symm.measurable (measurableSet_ball (x := sphereOfSU2 1) (ε := a))
  have he : sphereHomeomorphSU2 ⁻¹' {g | chord g < a} = ball (sphereOfSU2 1) a := by
    ext x
    change dist (sphereHomeomorphSU2.symm (sphereHomeomorphSU2 x)) _ < _ ↔ _
    rw [Homeomorph.symm_apply_apply, mem_ball]
  rw [measureReal_def, ← measurePreserving_sphereHomeomorphSU2.map_eq,
    Measure.map_apply sphereHomeomorphSU2.measurable hm, he]
  exact sphere_cap ha ha' _

/-- The radius used for the weighted three-orientation estimate. -/
theorem haar_cap_scale {b : ℝ} (hb : 1 ≤ b) :
    1 / (256 * b ^ 2) ≤ su2Haar.real {g | chord g < (Real.sqrt b)⁻¹} := by
  have hb' : 0 < b := by linarith
  have hs : 1 ≤ Real.sqrt b := Real.one_le_sqrt.mpr hb
  have hr : (Real.sqrt b)⁻¹ ≤ 2 := (inv_le_one_of_one_le₀ hs).trans (by norm_num)
  refine le_trans (le_of_eq ?_) (haar_cap (by positivity) hr)
  rw [div_pow, inv_pow, show Real.sqrt b ^ 4 = b ^ 2 by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hb'.le]]
  field_simp
  ring

/-- Product reference mass on the three positive links at each site. -/
theorem all_links_cap [Fintype (LatticeLink 3 L)] {b : ℝ} (hb : 1 ≤ b) :
    (1 / (256 * b ^ 2)) ^ (3 * L ^ 3) ≤
      (Measure.pi fun _ : LatticeLink 3 L ↦ su2Haar).real
        {U | ∀ l, chord (U l) < (Real.sqrt b)⁻¹} := by
  let e : LatticeLink 3 L ≃ FinLatticeSites 3 L × Fin 3 :=
    ⟨fun l ↦ (l.site, l.dir), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hc : Fintype.card (LatticeLink 3 L) = 3 * L ^ 3 := by
    rw [Fintype.card_congr e]
    simp [FinLatticeSites, ZMod.card, mul_comm]
  let B := {g | chord g < (Real.sqrt b)⁻¹}
  have he : {U : LatticeLink 3 L → SU2 | ∀ l, chord (U l) < (Real.sqrt b)⁻¹} =
      univ.pi fun _ ↦ B := by
    ext U
    simp [Set.mem_pi, B]
  rw [measureReal_def, he, Measure.pi_pi, Finset.prod_const, Finset.card_univ, hc,
    ENNReal.toReal_pow]
  exact pow_le_pow_left₀ (by positivity) (haar_cap_scale hb) _

/-- Weighted trace-deficit cost, counting each positive plaquette orientation once. -/
def cost (βh βv : ℝ) (U : GaugeConnection SU2 3 L) : ℝ :=
  let D := fun p ↦ 2 - (Matrix.trace (plaquetteHolonomy (G := SU2) U p).val).re
  ∑ x, (βh * D ⟨x, 0, 1, by decide⟩ +
    βv * (D ⟨x, 0, 2, by decide⟩ + D ⟨x, 1, 2, by decide⟩))

/-- One horizontal and two vertical plaquettes per anchor cost at most sixteen together. -/
theorem cost_cap {βh βv : ℝ} (hh : 0 ≤ βh) (hv : 0 ≤ βv) (hb : 1 ≤ βh + 2 * βv)
    (U : GaugeConnection SU2 3 L) (h : ∀ l, chord (U l) < (Real.sqrt (βh + 2 * βv))⁻¹) :
    cost βh βv U ≤ 16 * (L : ℝ) ^ 3 := by
  let b := βh + 2 * βv
  have hb' : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hd (p : LatticePlaquette 3 L) :
      2 - (Matrix.trace (plaquetteHolonomy (G := SU2) U p).val).re ≤ 16 / b := by
    refine (plaquette_cap U p h).trans_eq ?_
    rw [inv_pow, Real.sq_sqrt hb'.le, div_eq_mul_inv]
  unfold cost
  refine (Finset.sum_le_sum fun x _ ↦ add_le_add
    (mul_le_mul_of_nonneg_left (hd _) hh)
    (mul_le_mul_of_nonneg_left (add_le_add (hd _) (hd _)) hv)).trans_eq ?_
  have hc : βh * (16 / b) + βv * (16 / b + 16 / b) = 16 := by
    field_simp
    unfold b
    ring
  rw [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  simp [FinLatticeSites, ZMod.card]

/-- The all-bad cube condition on horizontal trace deficits forces a macroscopic cost. -/
theorem cost_lower {βh βv ε : ℝ} (hh : 0 ≤ βh) (hv : 0 ≤ βv) (he : 0 ≤ ε)
    (U : GaugeConnection SU2 3 L)
    (h : ∀ x, ε ≤ chord (plaquetteHolonomy U ⟨x, 0, 1, by decide⟩) ^ 2 ∨
      ε ≤ chord (plaquetteHolonomy U ⟨siteShift 3 L x 2, 0, 1, by decide⟩) ^ 2) :
    βh * ε / 2 * (L : ℝ) ^ 3 ≤ cost βh βv U := by
  have hl := horizontal_lower (fun p ↦ chord (plaquetteHolonomy U p) ^ 2)
    (fun _ ↦ sq_nonneg _) he h
  rw [show βh * ε / 2 * (L : ℝ) ^ 3 = βh * (ε * L ^ 3 / 2) by ring]
  refine (mul_le_mul_of_nonneg_left hl hh).trans ?_
  rw [Finset.mul_sum]
  unfold cost
  apply Finset.sum_le_sum
  intro x _
  simp only [trace_deficit]
  exact le_add_of_nonneg_right (mul_nonneg hv (add_nonneg (sq_nonneg _) (sq_nonneg _)))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {S : Ω → ℝ} {A C : Set Ω}

/-- The positive cap bounds the denominator of the normalized Gibbs probability from below. -/
theorem gibbs_bound (hm : Measurable S) (hn : ∀ x, 0 ≤ S x)
    (hA : MeasurableSet A) (hC : MeasurableSet C) {α γ c : ℝ}
    (high : ∀ x ∈ A, α ≤ S x) (low : ∀ x ∈ C, S x ≤ γ)
    (hc : 0 < c) (mass : c ≤ μ.real C) :
    (μ.tilted fun x ↦ -S x).real A ≤ Real.exp (γ - α) / c := by
  let f := fun x ↦ Real.exp (-S x)
  have hi : Integrable f μ := (integrable_const (1 : ℝ)).mono
    (hm.neg.exp.aestronglyMeasurable) (ae_of_all _ fun x ↦ by
      simp [f, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, hn])
  have hl : Real.exp (-γ) * c ≤ ∫ x, f x ∂μ := by
    refine (mul_le_mul_of_nonneg_left mass (Real.exp_pos (-γ)).le).trans ?_
    refine (setIntegral_ge_of_const_le_real hC (measure_ne_top _ _)
      (fun x hx ↦ Real.exp_le_exp.mpr (neg_le_neg (low x hx))) hi.integrableOn).trans ?_
    exact setIntegral_le_integral hi (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  have hp := mul_pos (Real.exp_pos (-γ)) hc
  have hu : (∫ x in A, f x ∂μ) ≤ Real.exp (-α) := by
    refine (setIntegral_mono_on hi.integrableOn (integrable_const _) hA
      (fun x hx ↦ Real.exp_le_exp.mpr (neg_le_neg (high x hx)))).trans ?_
    rw [setIntegral_const, smul_eq_mul]
    exact mul_le_of_le_one_left (Real.exp_pos _).le measureReal_le_one
  rw [measureReal_def, tilted_apply_eq_ofReal_integral, integral_div,
    ENNReal.toReal_ofReal (div_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      (hp.le.trans hl)), show γ - α = -α - -γ by ring, Real.exp_sub, div_div]
  exact div_le_div₀ (Real.exp_pos _).le hu hp hl

/-- Three links per site and the one-link chordal estimate give this crude coefficient. -/
def q0 (βh βv ε : ℝ) : ℝ :=
  Real.exp (16 - βh * ε / 2) * 256 ^ 3 * (βh + 2 * βv) ^ 6

/-- The all-bad event is compared to a supplied common-cap mass in volume M. -/
theorem all_bad_bound (hm : Measurable S) (hn : ∀ x, 0 ≤ S x)
    (hA : MeasurableSet A) (hC : MeasurableSet C) {βh βv ε : ℝ} {M : ℕ}
    (hb : 1 ≤ βh + 2 * βv)
    (high : ∀ x ∈ A, βh * ε / 2 * M ≤ S x) (low : ∀ x ∈ C, S x ≤ 16 * M)
    (mass : (1 / (256 * (βh + 2 * βv) ^ 2)) ^ (3 * M) ≤ μ.real C) :
    (μ.tilted fun x ↦ -S x).real A ≤ q0 βh βv ε ^ M := by
  have hb' : 0 < βh + 2 * βv := by linarith
  refine (gibbs_bound hm hn hA hC high low (by positivity) mass).trans_eq ?_
  rw [show 16 * (M : ℝ) - βh * ε / 2 * M = M * (16 - βh * ε / 2) by ring,
    Real.exp_natCast_mul, pow_mul, ← div_pow, q0]
  congr 1
  rw [one_div, inv_pow, div_inv_eq_mul]
  ring

/-- A measurable event forcing every cube to be bad in the finite anisotropic law. -/
theorem torus_bound [Fintype (LatticeLink 3 L)] {βh βv ε : ℝ}
    (hh : 0 ≤ βh) (hv : 0 ≤ βv) (he : 0 ≤ ε) (hb : 1 ≤ βh + 2 * βv)
    {E : Set (LatticeLink 3 L → SU2)} (hE : MeasurableSet E)
    (bad : ∀ U ∈ E, ∀ x, ε ≤ chord (plaquetteHolonomy U ⟨x, 0, 1, by decide⟩) ^ 2 ∨
      ε ≤ chord (plaquetteHolonomy U ⟨siteShift 3 L x 2, 0, 1, by decide⟩) ^ 2) :
    ((Measure.pi fun _ : LatticeLink 3 L ↦ su2Haar).tilted
      fun U ↦ -cost βh βv U).real E ≤ q0 βh βv ε ^ (L ^ 3) := by
  have hc : Continuous chord := sphereHomeomorphSU2.symm.continuous.dist continuous_const
  have hm : Measurable (fun U : LatticeLink 3 L → SU2 ↦ cost βh βv U) := by
    apply Continuous.measurable
    simp only [cost, trace_deficit, plaquetteHolonomy]
    fun_prop
  have hn (U : LatticeLink 3 L → SU2) : 0 ≤ cost βh βv U := by
    simp only [cost, trace_deficit]
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  have hC : MeasurableSet {U : LatticeLink 3 L → SU2 |
      ∀ l, chord (U l) < (Real.sqrt (βh + 2 * βv))⁻¹} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun l ↦ measurableSet_lt
      (hc.measurable.comp (measurable_pi_apply l)) measurable_const
  refine all_bad_bound hm hn hE hC hb ?_ ?_ (all_links_cap hb)
  · exact fun U hU ↦ by simpa using cost_lower hh hv he U (bad U hU)
  · exact fun U hU ↦ by simpa using cost_cap hh hv hb U hU

/-- Conditional on the powered chessboard inequality. The case of zero selections is included. -/
theorem powered_rarity {p P q : ℝ} {M k : ℕ} (hM : M ≠ 0)
    (hp : 0 ≤ p) (h1 : p ≤ 1) (hP : 0 ≤ P) (hq : 0 ≤ q)
    (hall : P ≤ q ^ M) (chessboard : p ^ M ≤ P ^ k) :
    p ≤ (min 1 q) ^ k := by
  rcases le_total 1 q with h | h
  · simpa [min_eq_left h] using h1
  rw [min_eq_right h]
  apply (pow_le_pow_iff_left₀ hp (pow_nonneg hq _) hM).mp
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  exact chessboard.trans (pow_le_pow_left₀ hP hall k)

/-- Exact coarse coefficient check at βh = 200, βv = ε = 1 and box side 2. -/
theorem box_canary : min 1 (2 ^ 2 * min 1 (q0 200 1 1)) < (1 : ℝ) / 1000 := by
  refine lt_of_le_of_lt ((min_le_right _ _).trans
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))) ?_
  have he : (2 : ℝ) ^ 84 ≤ Real.exp 84 := by
    rw [show (84 : ℝ) = (84 : ℕ) * (1 : ℝ) by norm_num, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 84
  rw [q0, show (16 - 200 * (1 : ℝ) / 2) = -84 by norm_num, Real.exp_neg]
  field_simp
  linarith

end SKEFTHawking.LatticeGauge.FiniteRarity
