import SKEFTHawking.ADMFormalism
import SKEFTHawking.L3StationaryNozzle

/-!
# Stationary radial flow on flat slices

Work in geometric units at positive areal radius. The reduction inputs are flat spatial
geometry, orthonormal components of K given below, and the flat radial divergence formula
for a spherical tensor. We evaluate the ADM constraints with those inputs. We do not
derive the slicing, the evolution equations or a surface integral at spatial infinity.
The mass here is quasi-local. The final horizon statement concerns the stationary
longitudinal block with the transverse lift of L3StationaryNozzle.
-/

noncomputable section
namespace SKEFTHawking.StationaryRadialMass

open ADMFormalism

/-- Inverse spatial metric in the orthonormal frame. -/
def flat : SpatialMetric := fun i j ↦ if i = j then 1 else 0

/-- Principal curvatures with the convention giving trace −3H for v = Hr. -/
def curvature (v : ℝ → ℝ) (r : ℝ) : ExtrinsicCurvature :=
  fun i j ↦ if i = j then (if i = 0 then -deriv v r else -v r / r) else 0

variable {v : ℝ → ℝ} {r ρ : ℝ}

/-- Trace in the radial frame. -/
theorem trace_eq (v : ℝ → ℝ) (r : ℝ) :
    extrinsicCurvatureTrace (curvature v r) flat = -deriv v r - 2 * v r / r := by
  norm_num [extrinsicCurvatureTrace, sumFin3, flat, curvature]
  ring

/-- Full contraction in the same frame. -/
theorem squared_eq (v : ℝ → ℝ) (r : ℝ) :
    extrinsicCurvatureSquared (curvature v r) flat =
      deriv v r ^ 2 + 2 * (v r / r) ^ 2 := by
  norm_num [extrinsicCurvatureSquared, sumFin3, flat, curvature]
  ring

/-- Diagonal of K − γ tr K, index zero radial and indices one and two tangential. -/
def reduced (v : ℝ → ℝ) (i : Fin 3) (r : ℝ) : ℝ :=
  curvature v r i i - extrinsicCurvatureTrace (curvature v r) flat

/-- Flat spherical radial divergence of the momentum tensor. -/
def radialDiv (v : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (reduced v 0) r + 2 / r * (reduced v 0 r - reduced v 1 r)

/-- The derivative of the radial entry cancels the two angular contributions. -/
theorem radialDiv_zero (hr : 0 < r) (hv : DifferentiableAt ℝ v r) :
    radialDiv v r = 0 := by
  have h : reduced v 0 = fun x ↦ 2 * v x / x := by
    funext x
    simp [reduced, trace_eq, curvature]
  unfold radialDiv
  erw [h, ((hv.hasDerivAt.const_mul 2).div (hasDerivAt_id' r) hr.ne').deriv]
  simp [reduced, trace_eq, curvature]
  field_simp
  ring

/-- The radial constraint therefore requires exactly zero radial current. -/
theorem momentum_iff (hr : 0 < r) (hv : DifferentiableAt ℝ v r) (j : ℝ) :
    momentumConstraint_i (radialDiv v r) j = 0 ↔ j = 0 := by
  simp [momentumConstraint_i, radialDiv_zero hr hv, Real.pi_ne_zero]

/-- Flat-slice Hamiltonian residual. -/
def residual (v : ℝ → ℝ) (r ρ : ℝ) : ℝ :=
  hamiltonianConstraint 0 (extrinsicCurvatureTrace (curvature v r) flat)
    (extrinsicCurvatureSquared (curvature v r) flat) ρ

/-- Quasi-local mass inside the sphere of radius r. -/
def mass (v : ℝ → ℝ) (r : ℝ) : ℝ := r * v r ^ 2 / 2

/-- Product rule, also valid at stagnation. -/
theorem mass_deriv (hv : DifferentiableAt ℝ v r) :
    HasDerivAt (mass v) ((v r ^ 2 + 2 * r * v r * deriv v r) / 2) r := by
  convert ((hasDerivAt_id' r).mul (hv.hasDerivAt.pow 2)).div_const 2 using 1
  · rfl
  simp only [Pi.pow_apply]
  ring

/-- Exact residual identity before imposing any field equation. -/
theorem residual_mass (hr : 0 < r) (hv : DifferentiableAt ℝ v r) (ρ : ℝ) :
    r ^ 2 / 4 * residual v r ρ = deriv (mass v) r - 4 * Real.pi * r ^ 2 * ρ := by
  rw [residual, trace_eq, squared_eq, hamiltonianConstraint, (mass_deriv hv).deriv]
  field_simp
  ring

/-- A pointwise equivalence, independent of the sign or vanishing of the velocity. -/
theorem constraint_iff (hr : 0 < r) (hv : DifferentiableAt ℝ v r) :
    residual v r ρ = 0 ↔ deriv (mass v) r = 4 * Real.pi * r ^ 2 * ρ := by
  rw [← sub_eq_zero (a := deriv (mass v) r), ← residual_mass hr hv, mul_eq_zero]
  simp [hr.ne']

/-- Unit sound speed and unit conformal factor identify the inverse radial entry. -/
theorem inverse_radial (v : ℝ → ℝ) (hr : 0 < r) :
    1 - 2 * mass v r / r = AcousticMetric.acousticMetricInv (v r) 1 1 1 1 := by
  change _ = 1 / 1 * ((1 ^ 2 - v r ^ 2) / 1 ^ 2)
  unfold mass
  field_simp

/-- Contraction identity written directly with the derivative of twice the mass. -/
theorem contraction (hr : 0 < r) (hv : DifferentiableAt ℝ v r) :
    extrinsicCurvatureTrace (curvature v r) flat ^ 2 -
      extrinsicCurvatureSquared (curvature v r) flat =
      2 / r ^ 2 * deriv (fun x ↦ x * v x ^ 2) r := by
  erw [trace_eq, squared_eq, ((hasDerivAt_id' r).mul (hv.hasDerivAt.pow 2)).deriv]
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- Subtract any primitive of the shell density. Connectedness of the positive ray
gives one integration constant. Equality on that open ray also suffices for the converse. -/
theorem constraint_iff_primitive (hv : ∀ x > 0, DifferentiableAt ℝ v x)
    (d F : ℝ → ℝ) (hF : ∀ x > 0, HasDerivAt F (4 * Real.pi * x ^ 2 * d x) x) :
    (∀ x > 0, residual v x (d x) = 0) ↔ ∃ M, ∀ x > 0, mass v x = M + F x := by
  constructor
  · intro h
    have hd : ∀ x > 0, HasDerivAt (mass v - F) 0 x := by
      intro x hx
      have hm := (mass_deriv (hv x hx)).differentiableAt.hasDerivAt
      rw [(constraint_iff hx (hv x hx)).mp (h x hx)] at hm
      simpa using hm.sub (hF x hx)
    obtain ⟨M, hM⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero
      (convex_Ioi (0 : ℝ)).isPreconnected
      (show DifferentiableOn ℝ (mass v - F) (Set.Ioi 0) from
        fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hd x hx).deriv)
    exact ⟨M, fun x hx ↦ sub_eq_iff_eq_add.mp (hM x hx)⟩
  · rintro ⟨M, hM⟩ x hx
    apply (constraint_iff hx (hv x hx)).mpr
    exact (((hF x hx).const_add M).congr_of_eventuallyEq
      (f₁ := mass v) (Filter.eventually_of_mem (lt_mem_nhds hx) (fun y hy ↦ hM y hy))).deriv

/-- Vacuum is exactly constancy of the quasi-local mass. -/
theorem vacuum_iff_constant (hv : ∀ x > 0, DifferentiableAt ℝ v x) :
    (∀ x > 0, residual v x 0 = 0) ↔ ∃ M, ∀ x > 0, mass v x = M := by
  simpa using constraint_iff_primitive hv (fun _ ↦ 0) (fun _ ↦ 0)
    (fun x _ ↦ by simpa using hasDerivAt_const x (0 : ℝ))

/-- Flat-slice vacuum determines the speed squared, including M = 0. -/
theorem vacuum_iff_speed (hv : ∀ x > 0, DifferentiableAt ℝ v x) :
    (∀ x > 0, residual v x 0 = 0) ↔ ∃ M ≥ 0, ∀ x > 0, v x ^ 2 = 2 * M / x := by
  rw [vacuum_iff_constant hv]
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M, ?_, fun x hx ↦ ?_⟩
    · rw [← hM 1 one_pos, mass]
      positivity
    rw [← hM x hx, mass]
    field_simp
  · rintro ⟨M, -, hM⟩
    refine ⟨M, fun x hx ↦ ?_⟩
    rw [mass, hM x hx]
    field_simp

/-- A cosmological density contributes Λr³/6 to the mass. -/
theorem lambda_iff_mass (hv : ∀ x > 0, DifferentiableAt ℝ v x) (Λ : ℝ) :
    (∀ x > 0, residual v x (Λ / (8 * Real.pi)) = 0) ↔
      ∃ M, ∀ x > 0, mass v x = M + Λ * x ^ 3 / 6 := by
  apply constraint_iff_primitive hv (fun _ ↦ Λ / (8 * Real.pi)) (fun x ↦ Λ * x ^ 3 / 6)
  intro x _
  convert (((hasDerivAt_id' x).pow 3).const_mul Λ).div_const 6 using 1
  field_simp
  ring

/-- The constant source gives the Schwarzschild–de Sitter speed law. -/
theorem lambda_iff_speed (hv : ∀ x > 0, DifferentiableAt ℝ v x) (Λ : ℝ) :
    (∀ x > 0, residual v x (Λ / (8 * Real.pi)) = 0) ↔
      ∃ M, ∀ x > 0, v x ^ 2 = 2 * M / x + Λ * x ^ 2 / 3 := by
  rw [lambda_iff_mass hv]
  refine exists_congr fun M ↦ forall_congr' fun x ↦ forall_congr' fun hx ↦ ?_
  unfold mass
  field_simp
  constructor <;> intro h <;> linarith

/-- Ingoing Schwarzschild profile at positive mass. -/
theorem schwarzschild {M : ℝ} (hM : 0 < M) (hr : 0 < r) :
    mass (fun x ↦ -Real.sqrt (2 * M / x)) r = M ∧
    residual (fun x ↦ -Real.sqrt (2 * M / x)) r 0 = 0 := by
  have hv : ∀ x > 0, DifferentiableAt ℝ (fun y ↦ -Real.sqrt (2 * M / y)) x := by
    intro x hx
    exact (((differentiableAt_const _).div (hasDerivAt_id' x).differentiableAt hx.ne').sqrt
      (by change 2 * M / x ≠ 0; positivity)).neg
  have hm : ∀ x > 0, mass (fun y ↦ -Real.sqrt (2 * M / y)) x = M := by
    intro x hx
    rw [mass, neg_sq, Real.sq_sqrt (by positivity)]
    field_simp
  exact ⟨hm r hr, (vacuum_iff_constant hv).mpr ⟨M, hm⟩ r hr⟩

/-- The de Sitter profile uses precisely the native flat-slicing constraint. -/
theorem deSitter (H Λ : ℝ) (hr : 0 < r) :
    mass (fun x ↦ H * x) r = H ^ 2 * r ^ 3 / 2 ∧
    (residual (fun x ↦ H * x) r (Λ / (8 * Real.pi)) = 0 ↔ Λ = 3 * H ^ 2) := by
  refine ⟨by unfold mass; ring, ?_⟩
  rw [residual, trace_eq, squared_eq, ((hasDerivAt_id' r).const_mul H).deriv]
  convert deSitter_flat_slicing_hamiltonian_iff H Λ using 3 <;> field_simp <;> ring

/-- The inverse-square radial flow has constant flux through concentric spheres. -/
def incompressible (a x : ℝ) : ℝ := -a / x ^ 2

/-- Its mass falls as the inverse cube when the flux is nonzero. -/
theorem incompressible_mass (a : ℝ) (hr : 0 < r) :
    r ^ 2 * incompressible a r = -a ∧ mass (incompressible a) r = a ^ 2 / (2 * r ^ 3) := by
  unfold mass incompressible
  constructor <;> field_simp

/-- The Hamiltonian constraint fixes the density uniquely for each flux. -/
theorem incompressible_iff (a : ℝ) (hr : 0 < r) :
    residual (incompressible a) r ρ = 0 ↔ ρ = -3 * a ^ 2 / (8 * Real.pi * r ^ 6) := by
  have hv : HasDerivAt (incompressible a) (2 * a / r ^ 3) r := by
    convert (hasDerivAt_const r (-a)).div ((hasDerivAt_id' r).pow 2) (by simpa using hr.ne')
      using 1
    · rfl
    simp only [Pi.pow_apply]
    field_simp
    ring
  rw [constraint_iff hr hv.differentiableAt, (mass_deriv hv.differentiableAt).deriv, hv.deriv]
  unfold incompressible
  field_simp
  constructor <;> intro h <;> linarith

/-- Negative density is unavoidable for nonzero flux, while zero flux forces vacuum. -/
theorem incompressible_sign {a : ℝ} (hr : 0 < r) (h : residual (incompressible a) r ρ = 0) :
    (ρ < 0 ↔ a ≠ 0) ∧ (ρ = 0 ↔ a = 0) := by
  rw [(incompressible_iff a hr).mp h]
  by_cases ha : a = 0
  · simp [ha]
  have hn : -3 * a ^ 2 / (8 * Real.pi * r ^ 6) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_ne_zero ha))
      (by positivity)
  exact ⟨iff_of_true hn ha, iff_of_false hn.ne ha⟩

/-- At either sonic branch the density determines the signed velocity slope. -/
theorem sonic_law (hr : 0 < r) (hv : DifferentiableAt ℝ v r)
    (hs : v r ^ 2 = 1) (hc : residual v r ρ = 0) :
    2 * r * v r * deriv v r = 8 * Real.pi * r ^ 2 * ρ - 1 := by
  have h := (constraint_iff hr hv).mp hc
  rw [(mass_deriv hv).deriv, hs] at h
  linarith

/-- Sign and degeneracy for the fixed forward time generator. -/
theorem sonic_sign (hr : 0 < r) (hv : DifferentiableAt ℝ v r)
    (hs : v r ^ 2 = 1) (hc : residual v r ρ = 0) :
    (0 < deriv v r ↔ 0 < v r * (8 * Real.pi * r ^ 2 * ρ - 1)) ∧
    (deriv v r = 0 ↔ 8 * Real.pi * r ^ 2 * ρ = 1) ∧
    (deriv v r < 0 ↔ v r * (8 * Real.pi * r ^ 2 * ρ - 1) < 0) := by
  have h := sonic_law hr hv hs hc
  have he : v r * (8 * Real.pi * r ^ 2 * ρ - 1) = 2 * r * deriv v r := by
    rw [← h]
    linear_combination 2 * r * deriv v r * hs
  have hn : v r ≠ 0 := by intro hz; simp [hz] at hs
  have hp : 0 < 2 * r := by positivity
  rw [he, ← sub_eq_zero (a := 8 * Real.pi * r ^ 2 * ρ), ← h]
  simp [mul_pos_iff_of_pos_left hp, hp.ne', hn]
  simpa using (mul_lt_mul_iff_right₀ hp (b := deriv v r) (c := 0)).symm

open L3StationaryNozzle

/-- Orient the longitudinal coordinate by σ = −v(r), so x = r + σz. The component
transforms by the same sign. At a sonic radius σ² = 1. -/
def oriented (v : ℝ → ℝ) (r z _y : ℝ) : ℝ := -v r * v (r + -v r * z)

/-- The two orientation factors cancel in the derivative. With unit sound speed and
conformal factor, the transverse lift has generator ∂t and nonaffinity v′(r). -/
theorem oriented_horizon (hv : DifferentiableAt ℝ v r) (hs : v r ^ 2 = 1) :
    LocalHorizon 1 (oriented v r) (fun _ _ ↦ 1) (fun _ ↦ deriv v r) := by
  apply local_horizon 1 one_ne_zero
  · exact fun _ ↦ one_pos
  · intro y
    simp [oriented, ← sq, hs]
  · intro y
    have hz := ((hasDerivAt_id' (0 : ℝ)).const_mul (-v r)).const_add r
    have hd : HasDerivAt v (deriv v r) (r + -v r * 0) := by simpa using hv.hasDerivAt
    have hg := (hd.comp (h := fun z ↦ r + -v r * z) 0 hz).const_mul (-v r)
    have he : -v r * (deriv v r * (-v r * 1)) = deriv v r := by
      linear_combination deriv v r * hs
    rw [he] at hg
    exact hg
  · exact fun _ ↦ differentiableAt_const _

/-- The signed nonaffinity of the lifted horizon follows directly from the density.
This is local to the stationary block, with no asymptotic normalization or global claim. -/
theorem density_horizon (hr : 0 < r) (hv : DifferentiableAt ℝ v r)
    (hs : v r ^ 2 = 1) (hc : residual v r ρ = 0) :
    LocalHorizon 1 (oriented v r) (fun _ _ ↦ 1)
      (fun _ ↦ v r * (8 * Real.pi * r ^ 2 * ρ - 1) / (2 * r)) := by
  have he : v r * (8 * Real.pi * r ^ 2 * ρ - 1) / (2 * r) = deriv v r := by
    rw [← sonic_law hr hv hs hc, div_eq_iff (by positivity : 2 * r ≠ 0)]
    linear_combination 2 * r * deriv v r * hs
  rw [he]
  exact oriented_horizon hv hs

/-- At a sonic sphere the cosmological source is critical precisely at Λr² = 1.
At a critical sphere the integration constant is fixed by its radius. -/
theorem lambda_degeneracy {M Λ : ℝ} (hr : 0 < r) (hv : DifferentiableAt ℝ v r)
    (hs : v r ^ 2 = 1) (hc : residual v r (Λ / (8 * Real.pi)) = 0)
    (hm : mass v r = M + Λ * r ^ 3 / 6) :
    (deriv v r = 0 ↔ Λ * r ^ 2 = 1) ∧ (deriv v r = 0 → M = r / 3) := by
  have h := (sonic_sign hr hv hs hc).2.1
  have he : 8 * Real.pi * r ^ 2 * (Λ / (8 * Real.pi)) = Λ * r ^ 2 := by
    field_simp
  rw [he] at h
  refine ⟨h, fun hd ↦ ?_⟩
  rw [mass, hs] at hm
  linear_combination -hm - r / 6 * (h.mp hd)

/-- The magnitude is independent of the orientation at the sonic point. -/
theorem sonic_magnitude (hr : 0 < r) (hv : DifferentiableAt ℝ v r)
    (hs : v r ^ 2 = 1) (hc : residual v r ρ = 0) :
    |deriv v r| = |8 * Real.pi * r ^ 2 * ρ - 1| / (2 * r) := by
  have ha : |v r| = 1 := by nlinarith [sq_abs (v r), abs_nonneg (v r)]
  rw [← sonic_law hr hv hs hc, abs_mul, abs_mul, ha, abs_of_pos (by positivity : 0 < 2 * r)]
  field_simp

/-- The vacuum slope has magnitude 1/(2r) on either branch. -/
theorem vacuum_magnitude (hr : 0 < r) (hv : DifferentiableAt ℝ v r)
    (hs : v r ^ 2 = 1) (hc : residual v r 0 = 0) :
    |deriv v r| = 1 / (2 * r) := by
  simpa using sonic_magnitude hr hv hs hc

/-- The inverse-square source has 8πr²ρ = −3 at a sonic sphere, giving four
times the magnitude of the vacuum nonaffinity at equal radius. -/
theorem incompressible_horizon {a : ℝ} (hr : 0 < r) (hs : incompressible a r ^ 2 = 1) :
    LocalHorizon 1 (oriented (incompressible a) r) (fun _ _ ↦ 1)
      (fun _ ↦ deriv (incompressible a) r) ∧ |deriv (incompressible a) r| = 2 / r := by
  have hv : DifferentiableAt ℝ (incompressible a) r := by
    unfold incompressible
    fun_prop (disch := positivity)
  refine ⟨oriented_horizon hv hs, ?_⟩
  have hc := (incompressible_iff a hr).mpr rfl
  have he : 8 * Real.pi * r ^ 2 * (-3 * a ^ 2 / (8 * Real.pi * r ^ 6)) = -3 := by
    unfold incompressible at hs
    field_simp at hs ⊢
    linarith
  rw [sonic_magnitude hr hv hs hc, he]
  norm_num
  ring

end SKEFTHawking.StationaryRadialMass
