import SKEFTHawking.AcousticMetric
import SKEFTHawking.QuasiOneDReduction

/-!
# Galilean pressure and longitudinal acoustic impedance

In unit mass conventions the derivatives of pressure here are with respect to μ.
The background and positive transverse weight W are fixed in the variation. Use W = 1
for an already integrated density. A channel interpretation assumes an admissible constant
transverse mode and the appropriate steady continuity law to discard the linear variation.
Only the local second variation is computed here. No boundary conditions are derived.
-/

noncomputable section

namespace SKEFTHawking.GalileanPressure

open AcousticMetric Matrix Topology

abbrev Coeff := Matrix (Fin 2) (Fin 2) ℝ

/-- Time and space entries of the symmetric pressure Hessian in phase derivatives. -/
def fluid (W ρ c v : ℝ) : Coeff :=
  !![W * (ρ / c ^ 2), W * (ρ / c ^ 2) * v;
     W * (ρ / c ^ 2) * v, W * ((ρ / c ^ 2) * v ^ 2 - ρ)]

/-- Chemical potential along a variation with phase derivatives (a,b). -/
def shifted (μ v a b s : ℝ) : ℝ := μ - s * (a + v * b) - s ^ 2 * b ^ 2 / 2

private theorem shifted_deriv (μ v a b s : ℝ) :
    HasDerivAt (shifted μ v a b) (-(a + v * b) - s * b ^ 2) s := by
  have h := hasDerivAt_id' s
  convert ((h.mul_const (a + v * b)).const_sub μ).sub
    (((h.pow 2).mul_const (b ^ 2)).div_const 2) using 1
  · rfl
  norm_num
  ring

/-- Actual second derivative of W P along every phase direction. The two pressure
derivatives are local inputs. The spatial diagonal includes the shift's acceleration. -/
theorem second_variation {P : ℝ → ℝ} {μ ρ c : ℝ}
    (hd : ∀ᶠ u in 𝓝 μ, DifferentiableAt ℝ P u)
    (hρ : HasDerivAt P ρ μ) (hc : HasDerivAt (deriv P) (ρ / c ^ 2) μ)
    (W v a b : ℝ) :
    HasDerivAt (deriv (fun s ↦ W * P (shifted μ v a b s)))
      (let F := fluid W ρ c v
       a * (F 0 0 * a + F 0 1 * b) + b * (F 1 0 * a + F 1 1 * b)) 0 := by
  have hz : μ = shifted μ v a b 0 := by simp [shifted]
  have h := shifted_deriv μ v a b 0
  have h₁ := hc.comp_of_eq 0 h hz
  have h₂ := ((hasDerivAt_id' (0 : ℝ)).mul_const (b ^ 2)).const_sub (-(a + v * b))
  have he : deriv (fun s ↦ W * P (shifted μ v a b s)) =ᶠ[𝓝 0]
      fun s ↦ W * (deriv P (shifted μ v a b s) * (-(a + v * b) - s * b ^ 2)) := by
    have ht := h.continuousAt.tendsto
    rw [← hz] at ht
    filter_upwards [ht.eventually hd] with s hs
    exact ((hs.hasDerivAt.comp s (shifted_deriv μ v a b s)).const_mul W).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert (h₁.mul h₂).const_mul W using 1
  · rfl
  simp [fluid, Function.comp_apply, ← hz, hρ.deriv]
  ring

/-- Intrinsic densitized inverse, evaluated independently of the pressure variation. -/
def metric (c v : ℝ) : Coeff := !![-1 / c, -v / c; -v / c, (c ^ 2 - v ^ 2) / c]

def impedance (W ρ c : ℝ) : ℝ := W * ρ / c

theorem metric_eq_inverse {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c) (v : ℝ) :
    metric c v = ρ • acousticMetricInv v c ρ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [metric, acousticMetricInv] <;> field_simp

theorem fluid_eq_weighted {c : ℝ} (hc : 0 < c) (W ρ v : ℝ) :
    fluid W ρ c v = (-impedance W ρ c) • metric c v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fluid, impedance, metric] <;> field_simp
  ring

theorem metric_det {c : ℝ} (hc : 0 < c) (v : ℝ) : (metric c v).det = -1 := by
  simp [metric, det_fin_two]
  field_simp
  ring

theorem fluid_det {c : ℝ} (hc : 0 < c) (W ρ v : ℝ) :
    (fluid W ρ c v).det = -(impedance W ρ c ^ 2) := by
  rw [fluid_eq_weighted hc, det_smul, metric_det hc]
  norm_num

/-- The pressure second variation in the source metric coordinates. Positivity of
the frozen data makes the overall weight strictly positive before the minus sign. -/
theorem pressure_metric {P : ℝ → ℝ} {μ ρ c W : ℝ}
    (hd : ∀ᶠ u in 𝓝 μ, DifferentiableAt ℝ P u)
    (hρ : HasDerivAt P ρ μ) (hc : HasDerivAt (deriv P) (ρ / c ^ 2) μ)
    (hw : 0 < W) (hr : 0 < ρ) (hs : 0 < c) (v a b : ℝ) :
    0 < impedance W ρ c ∧
    HasDerivAt (deriv (fun s ↦ W * P (shifted μ v a b s)))
      (let M := ρ • acousticMetricInv v c ρ;
       -impedance W ρ c * (a * (M 0 0 * a + M 0 1 * b) + b * (M 1 0 * a + M 1 1 * b))) 0 := by
  refine ⟨div_pos (mul_pos hw hr) hs, ?_⟩
  have h := second_variation hd hρ hc W v a b
  rw [fluid_eq_weighted hs, metric_eq_inverse hr hs] at h
  convert h using 1
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

/-- One component of the stationary coefficient flux in the existing wave operator. -/
def flux (A : ℝ → Coeff) (π : Spacetime1D → ℝ) (i : Fin 2) (p : Spacetime1D) : ℝ :=
  A p.x i 0 * partialT π p + A p.x i 1 * partialX π p

/-- Only the two differentiated flux components need derivatives. -/
def Regular (A : ℝ → Coeff) (π : Spacetime1D → ℝ) (p : Spacetime1D) : Prop :=
  DifferentiableAt ℝ (fun t ↦ flux A π 0 ⟨t, p.x⟩) p.t ∧
  DifferentiableAt ℝ (fun x ↦ flux A π 1 ⟨p.t, x⟩) p.x

theorem product_rule {A : ℝ → Coeff} {Z : ℝ → ℝ} {z : ℝ}
    {π : Spacetime1D → ℝ} {p : Spacetime1D}
    (hZ : HasDerivAt Z z p.x) (h : Regular A π p) :
    eomOperator (fun x ↦ (-Z x) • A x) π p =
      -Z p.x * eomOperator A π p - z * flux A π 1 p := by
  have hf (i : Fin 2) :
      flux (fun x ↦ (-Z x) • A x) π i = fun q ↦ -Z q.x * flux A π i q := by
    funext q
    simp [flux, mul_add, mul_assoc]
  let B := fun x ↦ (-Z x) • A x
  change partialT (flux B π 0) p + partialX (flux B π 1) p =
    -Z p.x * (partialT (flux A π 0) p + partialX (flux A π 1) p) - z * flux A π 1 p
  unfold B
  rw [hf, hf]
  unfold partialT partialX
  have hn : HasDerivAt (fun x ↦ -Z x) (-z) p.x := hZ.neg
  rw [(h.1.hasDerivAt.const_mul (-Z p.x)).deriv, (hn.fun_mul h.2.hasDerivAt).deriv]
  ring

variable {W ρ c v : ℝ → ℝ}

theorem fluid_operator (hc : ∀ x, 0 < c x)
    {π : Spacetime1D → ℝ} {p : Spacetime1D} {z : ℝ}
    (hZ : HasDerivAt (fun x ↦ impedance (W x) (ρ x) (c x)) z p.x)
    (h : Regular (fun x ↦ metric (c x) (v x)) π p) :
    eomOperator (fun x ↦ fluid (W x) (ρ x) (c x) (v x)) π p =
      -impedance (W p.x) (ρ p.x) (c p.x) *
        eomOperator (fun x ↦ metric (c x) (v x)) π p -
      z * flux (fun x ↦ metric (c x) (v x)) π 1 p := by
  simp_rw [fluid_eq_weighted (hc _)]
  exact product_rule hZ h

/-- For all regular fields at the point, equality with the prescribed multiplier
forces zero impedance derivative. At a sonic point the time probe is essential. -/
theorem operator_iff {A : ℝ → Coeff} {Z : ℝ → ℝ} {z : ℝ} {p : Spacetime1D}
    (hZ : HasDerivAt Z z p.x) (hd : (A p.x).det ≠ 0)
    (hrow : ∀ j, DifferentiableAt ℝ (fun x ↦ A x 1 j) p.x) :
    (∀ π, Regular A π p → eomOperator (fun x ↦ (-Z x) • A x) π p =
      -Z p.x * eomOperator A π p) ↔ z = 0 := by
  constructor
  · intro h
    have kill (π) (hr : Regular A π p) : z * flux A π 1 p = 0 := by
      have he := h π hr
      rw [product_rule hZ hr] at he
      exact sub_eq_self.mp he
    by_contra hn
    have h₀ : flux A Spacetime1D.t 1 p = 0 := by
      apply (mul_eq_zero.mp (kill Spacetime1D.t ?_)).resolve_left hn
      simpa [Regular, flux, partialT, partialX] using hrow 0
    have h₁ : flux A Spacetime1D.x 1 p = 0 := by
      apply (mul_eq_zero.mp (kill Spacetime1D.x ?_)).resolve_left hn
      simpa [Regular, flux, partialT, partialX] using hrow 1
    simp [flux, partialT, partialX] at h₀ h₁
    exact hd (by simp [det_fin_two, h₀, h₁])
  · intro hz π hr
    rw [product_rule hZ hr, hz, zero_mul, sub_zero]

/-- Constant positive impedance gives the same zero equation as the repository's
d'Alembertian. This uses the explicit metric entries, with no pressure/metric postulate. -/
theorem constant_impedance (bg : FluidBackground) {K : ℝ} (hK : 0 < K)
    (hw : ∀ x, impedance (W x) (bg.density x) (bg.soundSpeed x) = K)
    (π : Spacetime1D → ℝ) (p : Spacetime1D)
    (hr : Regular (fun x ↦ metric (bg.soundSpeed x) (bg.velocity x)) π p) :
    eomOperator (fun x ↦ fluid (W x) (bg.density x) (bg.soundSpeed x) (bg.velocity x)) π p = 0 ↔
      dAlembertian bg.velocity bg.soundSpeed bg.density π p = 0 := by
  have hZ : HasDerivAt (fun x ↦ impedance (W x) (bg.density x) (bg.soundSpeed x)) 0 p.x := by
    rw [funext hw]
    exact hasDerivAt_const _ _
  rw [fluid_operator bg.soundSpeed_pos hZ hr, hw, zero_mul, sub_zero]
  simp [dAlembertian, eomOperator, metric, hK.ne', (bg.density_pos p.x).ne']

/-- Equality on all regular probes throughout a connected open interval is equivalent
to constancy there. No inference from a single shared solution is required. -/
theorem fluid_operator_iff_constant {s : Set ℝ} (hs : IsOpen s) (hconn : IsPreconnected s)
    (hc : ∀ x, 0 < c x)
    (hz : ∀ x ∈ s, DifferentiableAt ℝ (fun y ↦ impedance (W y) (ρ y) (c y)) x)
    (hrow : ∀ x ∈ s, ∀ j, DifferentiableAt ℝ (fun y ↦ metric (c y) (v y) 1 j) x) :
    (∀ p : Spacetime1D, p.x ∈ s → ∀ π, Regular (fun x ↦ metric (c x) (v x)) π p →
      eomOperator (fun x ↦ fluid (W x) (ρ x) (c x) (v x)) π p =
        -impedance (W p.x) (ρ p.x) (c p.x) *
          eomOperator (fun x ↦ metric (c x) (v x)) π p) ↔
    ∃ K, ∀ x ∈ s, impedance (W x) (ρ x) (c x) = K := by
  let Z := fun x ↦ impedance (W x) (ρ x) (c x)
  let A := fun x ↦ metric (c x) (v x)
  have hdet (x) : (A x).det ≠ 0 := by simp [A, metric_det (hc x)]
  have hiff (p : Spacetime1D) (hp : p.x ∈ s) :=
    operator_iff (A := A) (p := p) (hz _ hp).hasDerivAt (hdet _) (hrow _ hp)
  simp_rw [fluid_eq_weighted (hc _)]
  constructor
  · intro h
    apply hs.exists_is_const_of_deriv_eq_zero hconn
      (show DifferentiableOn ℝ Z s from fun x hx ↦ (hz x hx).differentiableWithinAt)
    intro x hx
    exact (hiff ⟨0, x⟩ hx).mp (h ⟨0, x⟩ hx)
  · rintro ⟨K, hK⟩ p hp
    apply (hiff p hp).mpr
    have he : Z =ᶠ[𝓝 p.x] fun _ ↦ K := by
      filter_upwards [hs.mem_nhds hp] with x hx using hK x hx
    exact ((hasDerivAt_const p.x K).congr_of_eventuallyEq he).deriv

/-- Static unit-width control with zero current and c² = ρ. -/
def control : FluidBackground where
  density x := (1 + x ^ 2) ^ 2
  soundSpeed x := 1 + x ^ 2
  velocity _ := 0
  massCurrent := 0
  continuity x := mul_zero _
  density_pos x := by positivity
  soundSpeed_pos x := by positivity

def probe (p : Spacetime1D) : ℝ := p.t - Real.arctan p.x

private theorem probe_t (p : Spacetime1D) : partialT probe p = 1 := by
  exact ((hasDerivAt_id' p.t).sub_const (Real.arctan p.x)).deriv

private theorem probe_x (p : Spacetime1D) : partialX probe p = -(1 / (1 + p.x ^ 2)) := by
  exact ((Real.hasDerivAt_arctan p.x).const_sub p.t).deriv

/-- The metric equation holds everywhere while the pressure operator is 2x,
in particular 2 at x = 1. Both fluxes use the same smooth probe. -/
theorem adverse (p : Spacetime1D) :
    dAlembertian control.velocity control.soundSpeed control.density probe p = 0 ∧
    eomOperator (fun x ↦ fluid 1 (control.density x) (control.soundSpeed x)
      (control.velocity x)) probe p = 2 * p.x := by
  have hm (x : ℝ) :
      ((1 + x ^ 2) ^ 2 / (1 + x ^ 2)) * (1 + x ^ 2)⁻¹ = 1 := by
    have hx : 0 < 1 + x ^ 2 := by positivity
    field_simp
  have hf (x : ℝ) : (1 + x ^ 2) ^ 2 * (1 + x ^ 2)⁻¹ = 1 + x ^ 2 := by
    have hx : 0 < 1 + x ^ 2 := by positivity
    field_simp
  constructor
  · simp [dAlembertian, control, partialT, partialX, probe, Real.deriv_arctan, hm]
  · simp [eomOperator, control, fluid, probe_t, probe_x]
    simp [partialT, partialX, hf]

/-- For the control, the pressure P(u) = u²/2 at μ = ρ realizes both jet inputs. -/
theorem control_jet (x : ℝ) :
    let P := fun u : ℝ ↦ u ^ 2 / 2
    let μ := control.density x
    (∀ᶠ u in 𝓝 μ, DifferentiableAt ℝ P u) ∧ HasDerivAt P (control.density x) μ ∧
      HasDerivAt (deriv P) (control.density x / control.soundSpeed x ^ 2) μ := by
  have h (u : ℝ) : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) u u := by
    convert ((hasDerivAt_id' u).pow 2).div_const 2 using 1
    norm_num
  refine ⟨Filter.Eventually.of_forall (fun u ↦ (h u).differentiableAt), h _, ?_⟩
  have he : control.density x = control.soundSpeed x ^ 2 := rfl
  have hn := (control.density_pos x).ne'
  rw [funext (fun u ↦ (h u).deriv), ← he, div_self hn]
  exact hasDerivAt_id' _

/-- A real nonconstant solution in a homogeneous medium, for every constant weight. -/
theorem homogeneous_control (w : ℝ) (p : Spacetime1D) :
    eomOperator (fun _ ↦ fluid w 1 1 0) (fun q ↦ q.t - q.x) p = 0 ∧
      dAlembertian (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) (fun q ↦ q.t - q.x) p = 0 := by
  simp [eomOperator, fluid, partialT, partialX, dAlembertian]

/-! ## Conditional endpoint matching

Real reflected and transmitted amplitudes with a unit incident wave. Continuity of
amplitude and longitudinal current is imposed explicitly. The transfer limit, asymptotic
tails, transverse mode selection and frequency dependence are outside these statements.
-/

def Matches (H D R T : ℝ) : Prop := 1 + R = T ∧ H * (1 - R) = D * T

def transmission (H D : ℝ) : ℝ := 4 * H * D / (H + D) ^ 2

variable {H D R T : ℝ}

/-- Characterization in both directions supplies existence and uniqueness. -/
theorem matching_iff (hH : 0 < H) (hD : 0 < D) :
    Matches H D R T ↔ R = (H - D) / (H + D) ∧ T = 2 * H / (H + D) := by
  have hn := (add_pos hH hD).ne'
  unfold Matches
  constructor
  · rintro ⟨hT, he⟩
    subst T
    constructor <;> rw [eq_div_iff hn] <;> linarith
  · rintro ⟨rfl, rfl⟩
    constructor <;> field_simp <;> ring

/-- Flux normalization and conservation under the two matching equations. -/
theorem matching_flux (hH : 0 < H) (hD : 0 < D) (h : Matches H D R T) :
    D / H * T ^ 2 = transmission H D ∧ R ^ 2 + D / H * T ^ 2 = 1 := by
  obtain ⟨rfl, rfl⟩ := (matching_iff hH hD).mp h
  unfold transmission
  constructor <;> field_simp <;> ring

theorem transmission_bounds (hH : 0 < H) (hD : 0 < D) :
    0 < transmission H D ∧ transmission H D ≤ 1 := by
  unfold transmission
  exact ⟨by positivity, QuasiOneDReduction.greybody_zero_freq_le_one H D hH hD⟩

theorem transmission_eq_one (hH : 0 < H) (hD : 0 < D) :
    transmission H D = 1 ↔ H = D :=
  QuasiOneDReduction.greybody_zero_freq_eq_one H D hH hD

/-- Equal positive density and width, constant flow speed u, sonic speed c_H = u.
The restricted formula uses c_R at the other lead. -/
theorem constant_density_flux {w d u cR : ℝ}
    (hw : 0 < w) (hd : 0 < d) (hu : 0 < u) (hc : 0 < cR)
    (h : Matches (impedance w d u) (impedance w d cR) R T) :
    impedance w d cR / impedance w d u * T ^ 2 = 4 * cR * u / (cR + u) ^ 2 := by
  have hH : 0 < impedance w d u := by unfold impedance; positivity
  have hD : 0 < impedance w d cR := by unfold impedance; positivity
  rw [(matching_flux hH hD h).1]
  unfold transmission impedance
  field_simp

theorem unequal_control :
    Matches 1 4 (-3 / 5) (2 / 5) ∧ transmission 1 4 = 16 / 25 := by
  norm_num [Matches, transmission]

end SKEFTHawking.GalileanPressure
