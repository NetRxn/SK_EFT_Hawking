module

public import SKEFTHawking.MagnetizedTorus.MaxwellCurrent

/-!
# Ellipticity and the paired cutoff current on a regular static background

Use regular extensions of the metric coefficients to the reflected meridional plane.
The lapse and orbit-area factor tend to one at infinity and are strictly positive
including the axis. The R75 positive stream uses the signed shift +q Aφ.
We set the particle rest mass and c to one.
The reduced matter law is the linear energy cutoff in issue 264.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace SKEFTHawking.MagnetizedTorus.PairedTorus
open MaxwellExterior

structure Background where
  N : Plane → ℝ
  B : Plane → ℝ
  meridional : Plane → ℝ
  shift : Plane → ℝ
  lapse_cont : Continuous N
  orbit_cont : Continuous B
  meridional_cont : Continuous meridional
  shift_cont : Continuous shift
  lapse_pos : ∀ p, 0 < N p
  orbit_pos : ∀ p, 0 < B p
  lapse_flat : Tendsto N (cocompact Plane) (𝓝 1)
  orbit_flat : Tendsto B (cocompact Plane) (𝓝 1)

def coeff (g : Background) (p : Plane) := g.N p ^ 2 / g.B p

private theorem global_bounds (f : Plane → ℝ) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hlim : Tendsto f (cocompact Plane) (𝓝 1)) :
    ∃ c K : ℝ, 0 < c ∧ ∀ x, c ≤ f x ∧ f x ≤ K := by
  have h := hlim (Ioo_mem_nhds (by norm_num : (1:ℝ)/2 < 1) (by norm_num : (1:ℝ) < 2))
  obtain ⟨s, hs, htail⟩ := Filter.mem_cocompact.mp h
  obtain ⟨m, hm, hl⟩ := hs.exists_forall_le' hf.continuousOn (fun x _ ↦ hp x)
  obtain ⟨M, hM⟩ := hs.bddAbove_image hf.continuousOn
  refine ⟨min m (1/2), max M 2, lt_min hm (by norm_num), fun x ↦ ?_⟩
  by_cases hx : x ∈ s
  · exact ⟨(min_le_left ..).trans (hl x hx), (hM (mem_image_of_mem f hx)).trans (le_max_left ..)⟩
  · obtain ⟨h1,h2⟩ := htail hx
    exact ⟨(min_le_right ..).trans h1.le, h2.le.trans (le_max_right ..)⟩

/-- The required constants follow from regularity, positivity on the axis, and asymptotic
flatness of the physical coefficients. -/
theorem metric_bounds (g : Background) : ∃ c K : ℝ, 0 < c ∧ ∀ p, c ≤ coeff g p ∧ coeff g p ≤ K := by
  apply global_bounds _ ((g.lapse_cont.pow 2).div g.orbit_cont (fun p ↦ (g.orbit_pos p).ne'))
    (fun p ↦ div_pos (sq_pos_of_pos (g.lapse_pos p)) (g.orbit_pos p))
  simpa [coeff, Pi.div_def, Pi.pow_def] using (g.lapse_flat.pow 2).div g.orbit_flat (by norm_num)

theorem coeff_mem (g : Background) : MemLp (coeff g) ⊤ μ := by
  obtain ⟨c,K,hc,h⟩ := metric_bounds g
  apply memLp_top_of_bound (((g.lapse_cont.pow 2).div g.orbit_cont
    (fun p ↦ (g.orbit_pos p).ne')).aestronglyMeasurable) K
  apply Eventually.of_forall
  intro p
  change |coeff g p| ≤ K
  rw [abs_of_pos (hc.trans_le (h p).1)]
  exact (h p).2

/-- Static circumferential factor. -/
def circumference (g : Background) (p : Plane) := p.1 * g.B p / g.N p

/-- Positive energy-cutoff width at fixed orthonormal azimuthal momentum t. -/
def width (g : Background) (E : ℝ) (p : Plane) (t : ℝ) :=
  max 0 (E / g.N p - Real.sqrt (1+t^2))

/-- With γ = √(1+t²)+x, the meridional polar Jacobian cancels the inverse γ in
the azimuthal velocity. This is the remaining linear energy-cutoff integral. -/
theorem meridional_current_integral (g : Background) (E : ℝ) (p : Plane) (t : ℝ) :
    (∫ x in 0..width g E p t, max 0 (E - g.N p * (Real.sqrt (1+t^2) + x))) =
      g.N p * (width g E p t ^ 2 / 2) := by
  let w := width g E p t
  have hw : 0 ≤ w := le_max_left _ _
  by_cases hz : w = 0
  · change (∫ x in 0..w, _) = g.N p * (w^2 / 2)
    simp [hz]
  have hwa : w = E / g.N p - Real.sqrt (1+t^2) := by
    exact max_eq_right (by by_contra! hn; exact hz (max_eq_left hn.le))
  have hrel : g.N p * (Real.sqrt (1+t^2) + w) = E := by
    rw [hwa]
    field_simp [(g.lapse_pos p).ne']
    ring
  change (∫ x in 0..w, _) = g.N p * (w^2 / 2)
  calc
    _ = ∫ x in 0..w, g.N p * (w-x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      have hle := (Set.uIcc_of_le hw ▸ hx).2
      have heq : E - g.N p * (Real.sqrt (1+t^2) + x) = g.N p * (w-x) := by linarith only [hrel]
      dsimp only
      rw [heq, max_eq_right (mul_nonneg (g.lapse_pos p).le (sub_nonneg.mpr hle))]
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        (f := fun _ : ℝ ↦ w) (g := fun x : ℝ ↦ x)
        (continuous_const.intervalIntegrable ..) (continuous_id.intervalIntegrable ..),
        intervalIntegral.integral_const, integral_id]
      simp only [sub_zero, zero_pow (by decide : 2 ≠ 0), smul_eq_mul]
      ring

private theorem width_cont (g : Background) (E : ℝ) :
    Continuous (fun xt : Plane × ℝ ↦ width g E xt.1 xt.2) :=
  continuous_const.max ((continuous_const.div (g.lapse_cont.comp continuous_fst)
    (fun x ↦ (g.lapse_pos x.1).ne')).sub (continuous_const.add (continuous_snd.pow 2)).sqrt)

/-- The sub-rest-energy cutoff forces bounded spatial and momentum support before any
angular cutoff is imposed. -/
theorem cutoff_box (g : Background) {E : ℝ} (hE : E < 1) :
    ∃ s : Set Plane, IsCompact s ∧ ∃ P : ℝ, 0 ≤ P ∧
      ∀ p t, width g E p t ≠ 0 → p ∈ s ∧ t ∈ Icc (-P) P := by
  obtain ⟨s, hs, htail⟩ := Filter.mem_cocompact.mp (g.lapse_flat (Ioi_mem_nhds hE))
  obtain ⟨c, _, hc, hlo⟩ := global_bounds g.N g.lapse_cont g.lapse_pos g.lapse_flat
  refine ⟨s, hs, |E|/c, div_nonneg (abs_nonneg _) hc.le, fun p t hw ↦ ?_⟩
  have h : Real.sqrt (1+t^2) < E / g.N p := by
    by_contra! hn
    exact hw (max_eq_left (sub_nonpos.mpr hn))
  have hsqrt : 1 ≤ Real.sqrt (1+t^2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [sq_nonneg t]
  have ht : |t| ≤ Real.sqrt (1+t^2) := by
    rw [Real.le_sqrt (abs_nonneg _) (by positivity), sq_abs]
    linarith
  have hEN : g.N p < E := by simpa using (lt_div_iff₀ (g.lapse_pos p)).mp (hsqrt.trans_lt h)
  have he : 0 ≤ E := ((g.lapse_pos p).trans hEN).le
  have hP : |t| ≤ |E|/c := calc
    |t| ≤ E / g.N p := (ht.trans_lt h).le
    _ ≤ E / c := div_le_div_of_nonneg_left he hc (hlo p).1
    _ = _ := by rw [abs_of_nonneg he]
  refine ⟨?_, abs_le.mp hP⟩
  by_contra hn
  exact (lt_asymm hEN) (htail hn)

/-- A Borel angular law can have a jump at a cutoff. Only boundedness on compact
angular-momentum intervals is required. -/
structure AngularLaw where
  value : ℝ → ℝ
  measurable : Measurable value
  bounded : ∀ R : ℝ, ∃ M : ℝ, ∀ l, |l| ≤ R → |value l| ≤ M

def momentum (g : Background) (xt : Plane × ℝ) :=
  circumference g xt.1 * xt.2 + g.shift xt.1

private theorem momentum_cont (g : Background) : Continuous (momentum g) :=
  (((continuous_fst.mul g.orbit_cont).div g.lapse_cont
    (fun p ↦ (g.lapse_pos p).ne')).comp continuous_fst |>.mul continuous_snd).add
      (g.shift_cont.comp continuous_fst)

/-- Charge-weighted orthonormal paired moment before integration over azimuthal momentum.
Reflection of t conjugates the species, including the opposite canonical shift. -/
def moment (g : Background) (W : AngularLaw) (E q : ℝ) (xt : Plane × ℝ) :=
  2 * Real.pi * g.N xt.1 * q * xt.2 * (width g E xt.1 xt.2 ^ 2 / 2) *
    (W.value (momentum g xt) - W.value (momentum g (xt.1, -xt.2)))

def current (g : Background) (W : AngularLaw) (E q : ℝ) (p : Plane) :=
  ∫ t, moment g W E q (p,t)

/-- Physical meridional source for the Maxwell potential, per unit azimuth. -/
def source (g : Background) (W : AngularLaw) (E q : ℝ) (p : Plane) :=
  4 * Real.pi * g.N p * Real.exp (2 * g.meridional p) * current g W E q p

private theorem moment_meas (g : Background) (W : AngularLaw) (E q : ℝ) :
    Measurable (moment g W E q) := by
  have hn := g.lapse_cont.measurable
  have hw := (width_cont g E).measurable
  have hL := W.measurable.comp (momentum_cont g).measurable
  unfold moment
  exact (((((measurable_const.mul (hn.comp measurable_fst)).mul measurable_const).mul
    measurable_snd).mul ((hw.pow_const 2).div_const 2)).mul
    (hL.sub (hL.comp (measurable_fst.prodMk measurable_snd.neg))))

private theorem moment_box (g : Background) (W : AngularLaw) {E : ℝ} (hE : E < 1) (q : ℝ) :
    ∃ s : Set Plane, IsCompact s ∧ ∃ P C : ℝ, 0 ≤ C ∧
      (∀ p t, (p,t) ∉ s ×ˢ Icc (-P) P → moment g W E q (p,t) = 0) ∧
      ∀ p t, ‖moment g W E q (p,t)‖ ≤ C := by
  obtain ⟨s, hs, P, _, hcut⟩ := cutoff_box g hE
  let T := s ×ˢ Icc (-P) P
  have hT : IsCompact T := hs.prod isCompact_Icc
  obtain ⟨R, hR⟩ := hT.exists_bound_of_continuousOn (momentum_cont g).continuousOn
  obtain ⟨M, hM⟩ := W.bounded R
  let pref := fun xt : Plane × ℝ ↦ 2 * Real.pi * g.N xt.1 * q * xt.2 * (width g E xt.1 xt.2^2 / 2)
  have hc : Continuous pref := (((continuous_const.mul (g.lapse_cont.comp continuous_fst)).mul
    continuous_const).mul continuous_snd).mul (((width_cont g E).pow 2).div_const 2)
  obtain ⟨A,hA⟩ := hT.exists_bound_of_continuousOn hc.continuousOn
  have hout (p : Plane) (t : ℝ) (hx : (p,t) ∉ T) : moment g W E q (p,t) = 0 := by
    have hw : width g E p t = 0 := by_contra fun hn ↦ hx (hcut p t hn)
    simp [moment, hw]
  refine ⟨s, hs, P, |A| * (|M| + |M|), by positivity, hout, fun p t ↦ ?_⟩
  by_cases hpt : (p,t) ∈ T
  · have hneg : (p,-t) ∈ T := ⟨hpt.1, by
          obtain ⟨h1,h2⟩ := hpt.2
          exact ⟨by linarith, by linarith⟩⟩
    change ‖pref (p,t) * _‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul]
    apply mul_le_mul ((hA _ hpt).trans (le_abs_self A)) _ (abs_nonneg _) (abs_nonneg _)
    exact (abs_sub _ _).trans (add_le_add ((hM _ (hR _ hpt)).trans (le_abs_self M))
      ((hM _ (hR _ hneg)).trans (le_abs_self M)))
  · rw [hout _ _ hpt, norm_zero]
    positivity

/-- The azimuthal momentum integral is a genuine integrable moment at every spatial point. -/
theorem moment_integrable (g : Background) (W : AngularLaw) {E : ℝ} (hE : E < 1)
    (q : ℝ) (p : Plane) : Integrable (fun t ↦ moment g W E q (p,t)) := by
  obtain ⟨s, _, P, C, _, hz, hb⟩ := moment_box g W hE q
  have hcomp : HasCompactSupport (fun t ↦ moment g W E q (p,t)) :=
    HasCompactSupport.intro' isCompact_Icc isClosed_Icc (fun t ht ↦ hz p t (fun h ↦ ht h.2))
  apply memLp_one_iff_integrable.mp
  exact hcomp.memLp_of_bound ((moment_meas g W E q).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    C (Eventually.of_forall (hb p))

/-- The dual weight r√r times the physical source is square-integrable. This follows
from the kinetic cutoff, including when the angular population law has a measurable jump. -/
theorem source_mem (g : Background) (W : AngularLaw) {E : ℝ} (hE : E < 1) (q : ℝ) :
    MemLp (fun p ↦ p.1 * Real.sqrt p.1 * source g W E q p) 2 μ := by
  obtain ⟨s, hs, P, C, hC, hout, hbound⟩ := moment_box g W hE q
  let I := Icc (-P) P
  have hzero (p : Plane) (hp : p ∉ s) : current g W E q p = 0 := by
    unfold current
    simp only [show ∀ t, moment g W E q (p,t) = 0 from fun t ↦ hout p t (fun h ↦ hp h.1),
      integral_zero]
  have hb (p : Plane) : ‖current g W E q p‖ ≤ C * volume.real I := by
    unfold current
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := I)
      (fun t ht ↦ hout p t (fun h ↦ ht h.2))]
    exact norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top (fun t _ ↦ hbound p t)
  let factor := fun p : Plane ↦ p.1 * Real.sqrt p.1 * (4 * Real.pi * g.N p * Real.exp (2*g.meridional p))
  have hf : Continuous factor := (continuous_fst.mul continuous_fst.sqrt).mul
    ((continuous_const.mul g.lapse_cont).mul (continuous_const.mul g.meridional_cont).rexp)
  obtain ⟨K,hK⟩ := hs.exists_bound_of_continuousOn hf.continuousOn
  have hm : StronglyMeasurable (current g W E q) := (moment_meas g W E q).stronglyMeasurable.integral_prod_right'
  have hc : HasCompactSupport (fun p ↦ factor p * current g W E q p) :=
    HasCompactSupport.intro' hs hs.isClosed (fun p hp ↦ by rw [hzero p hp, mul_zero])
  have hmem : MemLp (fun p ↦ factor p * current g W E q p) 2 μ := by
    apply hc.memLp_of_bound (hf.stronglyMeasurable.mul hm).aestronglyMeasurable
      (|K| * (C * volume.real I))
    apply Eventually.of_forall
    intro p
    by_cases hp : p ∈ s
    · rw [norm_mul]
      exact mul_le_mul ((hK p hp).trans (le_abs_self _)) (hb p) (norm_nonneg _) (abs_nonneg _)
    · rw [hzero p hp, mul_zero, norm_zero]
      positivity
  simpa only [factor, source, mul_assoc] using hmem

/-- Continuous load induced by the actual paired moment for the specified background. -/
def torusLoad (g : Background) (W : AngularLaw) {E : ℝ} (hE : E < 1) (q : ℝ) :
    energySpace →L[ℝ] ℝ :=
  MaxwellCurrent.load (source g W E q) (source_mem g W hE q)

theorem torusLoad_test (g : Background) (W : AngularLaw) {E : ℝ} (hE : E < 1)
    (q : ℝ) (a : tests) :
    torusLoad g W hE q (ofTest a) = ∫ p, source g W E q p * (p.1^2 * a.val p) ∂μ :=
  MaxwellCurrent.load_test _ _ a

/-- For fixed metric and fixed fields in the particle law, exactly one energy vector
satisfies the physical weak equation against compact, axis-regular test amplitudes. -/
theorem existsUnique_test_solution (g : Background) (W : AngularLaw) {E : ℝ} (hE : E < 1) (q : ℝ) :
    ∃! u : energySpace, ∀ a : tests, form (coeff g) (coeff_mem g) u (ofTest a) =
      ∫ p, source g W E q p * (p.1^2 * a.val p) ∂μ := by
  obtain ⟨c, K, hc, hb⟩ := metric_bounds g
  obtain ⟨u, hu, huniq⟩ := existsUnique (coeff g) (coeff_mem g) hc
    (Eventually.of_forall (fun p ↦ (hb p).1)) (torusLoad g W hE q)
  refine ⟨u, fun a ↦ (hu (ofTest a)).trans (torusLoad_test g W hE q a), ?_⟩
  intro v hv
  apply huniq
  have heq := dense_tests.equalizer ((form (coeff g) (coeff_mem g) v).continuous)
    (torusLoad g W hE q).continuous (funext fun a ↦ (hv a).trans (torusLoad_test g W hE q a).symm)
  exact congrFun heq

/-- The paired current vanishes in the uncharged control for any cutoff and shift. -/
theorem uncharged_current (g : Background) (W : AngularLaw) (E : ℝ) (p : Plane) :
    current g W E 0 p = 0 := by simp [current, moment]

/-- Insert the checkpoint convention for the signed canonical shift, q Aφ=q r²a. -/
def withMagneticPotential (g : Background) (q : ℝ) (a : Plane → ℝ) (ha : Continuous a) :
    Background := { g with
      shift := fun p ↦ q * p.1^2 * a p
      shift_cont := (continuous_const.mul (continuous_fst.pow 2)).mul ha }

def gate (l₀ l : ℝ) := max 0 (l - l₀)

/-- Fold the two biased angular streams into the per-species law. The half avoids
duplicating the normalization when the reflected charge population is added. -/
def streamLaw (C η l₀ : ℝ) : AngularLaw where
  value l := C/2 * ((1+η)*gate l₀ l + (1-η)*gate l₀ (-l))
  measurable := by unfold gate; fun_prop
  bounded R := by
    let f := fun l : ℝ ↦ C/2 * ((1+η)*gate l₀ l + (1-η)*gate l₀ (-l))
    have hc : Continuous f := by unfold f gate; fun_prop
    obtain ⟨K,hK⟩ := isCompact_Icc (a := -R) (b := R) |>.exists_bound_of_continuousOn hc.continuousOn
    exact ⟨K, fun l hl ↦ hK l (abs_le.mp hl)⟩

/-- Before pairing by reflection, the checkpoint's two streams have amplitudes 1±η,
opposite current signs, and opposite canonical shifts in their angular gates. -/
def streamMoment (g : Background) (C η l₀ E q : ℝ) (p : Plane) (t : ℝ) :=
  2 * Real.pi * g.N p * q * t * (width g E p t ^ 2 / 2) * C *
    ((1+η)*gate l₀ (circumference g p*t + g.shift p) -
      (1-η)*gate l₀ (circumference g p*t - g.shift p))

private theorem symmetrized (g : Background) (C η l₀ E q : ℝ) (p : Plane) (t : ℝ) :
    moment g (streamLaw C η l₀) E q (p,t) =
      (streamMoment g C η l₀ E q p t + streamMoment g C η l₀ E q p (-t))/2 := by
  simp only [moment, streamMoment, streamLaw, width, momentum, neg_sq,
    mul_neg, neg_add_rev, neg_neg]
  ring_nf

/-- Equality to the independently integrated two-stream law for the stored solver
convention, before numerical quadrature and nodal interpolation. -/
theorem current_eq_streams (g : Background) (C η l₀ E q : ℝ) (hE : E < 1) (p : Plane) :
    current g (streamLaw C η l₀) E q p = ∫ t, streamMoment g C η l₀ E q p t := by
  let f := streamMoment g C η l₀ E q p
  obtain ⟨_, _, P, _, hbox⟩ := cutoff_box g hE
  have hc : Continuous f := by
    unfold f streamMoment width gate
    fun_prop
  have hs : HasCompactSupport f := HasCompactSupport.intro' isCompact_Icc isClosed_Icc
    (fun t ht ↦ by
      have hw : width g E p t = 0 := by_contra fun hn ↦ ht (hbox p t hn).2
      simp [f, streamMoment, hw])
  have hf : Integrable f := hc.integrable_of_hasCompactSupport hs
  have hn : Integrable (fun t ↦ f (-t)) := hc.comp continuous_neg |>.integrable_of_hasCompactSupport
    (hs.comp_isClosedEmbedding (Homeomorph.neg ℝ).isClosedEmbedding)
  unfold current
  simp_rw [symmetrized]
  change (∫ t, (f t + f (-t))/2) = ∫ t, f t
  rw [integral_div, integral_add hf hn, integral_neg_eq_self f volume]
  ring

end SKEFTHawking.MagnetizedTorus.PairedTorus
