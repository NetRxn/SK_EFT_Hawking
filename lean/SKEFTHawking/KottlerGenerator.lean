import SKEFTHawking.KottlerHorizons
import SKEFTHawking.SphericalStationaryHorizon
import SKEFTHawking.StationaryRadialMass

/-!
# Stationary spherical generators at sonic radii

Use unit lapse and the coordinate generator ∂t, with the local radial coordinate z
oriented so the velocity along z is −1 at z = 0. Changing radial coordinates acts
on both the argument and component of the velocity. Reversing physical velocity
instead changes the signed derivative. All results are local to regular polar charts.
-/

noncomputable section

namespace SKEFTHawking.Kottler

open L3StationaryNozzle SphericalStationaryHorizon

variable {v : ℝ → ℝ} {r σ κ ρ M Λ : ℝ} {q : Axis → ℝ}

/-- A fixed nonzero multiple of ∂t has a unique nonaffinity. -/
theorem scaled_iff {R w : ℝ → ℝ} (h : HorizonAt R w q κ) {a k : ℝ} (ha : a ≠ 0) :
    (∀ i, a ^ 2 * gammaTT R w q i = k * (a * timeVector i)) ↔ k = a * κ := by
  refine ⟨fun e ↦ ?_, fun e ↦ e.symm ▸ h.rescale a⟩
  apply mul_right_cancel₀ ha
  simpa [timeVector] using (e timeAxis).symm.trans (h.rescale a timeAxis)

/-- The two radial orientation factors cancel in the connection coefficient.
The normal fixes the allowed sign of the radial velocity. -/
theorem oriented_iff (hr : 0 < r) (hv : DifferentiableAt ℝ v r) (hσ : σ ^ 2 = 1)
    (hz : q axialAxis = 0) (hs : Real.sin (q transverseAxis) ≠ 0) :
    HorizonAt (fun z ↦ r + σ * z) (fun z ↦ σ * v (r + σ * z)) q κ ↔
      σ * v r = -1 ∧ κ = deriv v r := by
  have build (hn : σ * v r = -1) :
      HorizonAt (fun z ↦ r + σ * z) (fun z ↦ σ * v (r + σ * z)) q (deriv v r) := by
    apply horizon _ _ _ _ ⟨by simpa [hz] using hr, hs⟩ hz
    · simpa using hn
    · have hd : HasDerivAt v (deriv v r) (r + σ * 0) := by simpa using hv.hasDerivAt
      have hg := (hd.comp (h := fun z ↦ r + σ * z) 0
        (((hasDerivAt_id' (0 : ℝ)).const_mul σ).const_add r)).const_mul σ
      have he : σ * (deriv v r * (σ * 1)) = deriv v r := by
        linear_combination deriv v r * hσ
      rw [he] at hg
      exact hg
    · fun_prop
  refine ⟨fun h ↦ ?_, fun ⟨hn, he⟩ ↦ he.symm ▸ build hn⟩
  have hn : σ * v r = -1 := by
    have e := h.normal axialAxis
    change 1 / (1 : ℝ) * -(σ * v (r + σ * q axialAxis)) = 1 at e
    simpa [hz, neg_eq_iff_eq_neg] using e
  exact ⟨hn, by simpa [timeVector] using
    (h.connection timeAxis).symm.trans ((build hn).connection timeAxis)⟩

/-- The Hamiltonian constraint determines the normalized nonaffinity at a sonic sphere. -/
theorem density_generator (hr : 0 < r) (hv : DifferentiableAt ℝ v r)
    (hu : v r ^ 2 = 1) (hc : StationaryRadialMass.residual v r ρ = 0)
    (hz : q axialAxis = 0) (hs : Real.sin (q transverseAxis) ≠ 0) :
    HorizonAt (fun z ↦ r + -v r * z) (fun z ↦ -v r * v (r + -v r * z)) q
      (v r * (8 * Real.pi * r ^ 2 * ρ - 1) / (2 * r)) := by
  apply (oriented_iff hr hv (by rw [neg_sq, hu]) hz hs).mpr
  refine ⟨by simp [← sq, hu], ?_⟩
  rw [← StationaryRadialMass.sonic_law hr hv hu hc, div_eq_iff (by positivity : 2 * r ≠ 0)]
  linear_combination 2 * r * deriv v r * hu

/-- Inward branch of the unit-lapse chart. The radicand is one at every lapse zero. -/
def inward (M Λ x : ℝ) : ℝ := -Real.sqrt (1 - lapse M Λ x)

/-- Local spherical horizon for the inward branch, in the translated areal coordinate. -/
def GeneratorAt (M Λ r : ℝ) (q : Axis → ℝ) (κ : ℝ) : Prop :=
  HorizonAt (fun z ↦ r + z) (fun z ↦ inward M Λ (r + z)) q κ

/-- The inward derivative at the root is half the outward lapse derivative. -/
theorem inward_deriv (hr : 0 < r) (hf : lapse M Λ r = 0) :
    HasDerivAt (inward M Λ) (deriv (lapse M Λ) r / 2) r := by
  have hd := (lapse_hasDerivAt M Λ hr).differentiableAt.hasDerivAt
  have e := ((hd.const_sub 1).sqrt (by simp [hf])).neg
  simp [hf, neg_div] at e
  exact e

/-- The time normal detects a root even without assuming positivity of the radicand.
The connection then fixes the coefficient for the coordinate generator. -/
theorem generator_iff (hr : 0 < r) (hz : q axialAxis = 0)
    (hs : Real.sin (q transverseAxis) ≠ 0) :
    GeneratorAt M Λ r q κ ↔ lapse M Λ r = 0 ∧ κ = deriv (lapse M Λ) r / 2 := by
  have atRoot (hf : lapse M Λ r = 0) :
      GeneratorAt M Λ r q κ ↔ κ = deriv (lapse M Λ) r / 2 := by
    have hd := inward_deriv hr hf
    have hu : inward M Λ r = -1 := by simp [inward, hf]
    simpa only [GeneratorAt, one_mul, hu, hd.deriv, true_and] using
      (oriented_iff (κ := κ) hr hd.differentiableAt (σ := 1) (by norm_num) hz hs)
  refine ⟨fun h ↦ ?_, fun ⟨hf, he⟩ ↦ (atRoot hf).mpr he⟩
  have hn := h.normal axialAxis
  change 1 / (1 : ℝ) * -(inward M Λ (r + q axialAxis)) = 1 at hn
  have he : Real.sqrt (1 - lapse M Λ r) = 1 := by simpa [hz, inward] using hn
  have hp : 0 < 1 - lapse M Λ r := Real.sqrt_pos.mp (by rw [he]; norm_num)
  have hf : lapse M Λ r = 0 := by
    have e := Real.sq_sqrt hp.le
    rw [he] at e
    linarith
  exact ⟨hf, (atRoot hf).mp h⟩

/-- For opposite physical velocity and the same time generator the coefficient
changes sign. Reflect z to keep the normal convention fixed. -/
theorem outward_generator (hr : 0 < r) (hf : lapse M Λ r = 0)
    (hz : q axialAxis = 0) (hs : Real.sin (q transverseAxis) ≠ 0) :
    HorizonAt (fun z ↦ r - z) (fun z ↦ inward M Λ (r - z)) q
      (-(deriv (lapse M Λ) r / 2)) := by
  have hd := (inward_deriv hr hf).neg
  have hu : inward M Λ r = -1 := by simp [inward, hf]
  simpa [sub_eq_add_neg] using
    (oriented_iff (κ := -(deriv (lapse M Λ) r / 2)) hr hd.differentiableAt
      (σ := -1) (by norm_num) hz hs).mpr ⟨by simp [hu], hd.deriv.symm⟩

/-- Exactly two positive radii, with opposite signs and strictly larger inner magnitude
for the common time normalization. Each chart is centered at its own radius. -/
theorem subcritical_generators (hM : 0 < M) (hΛ : 0 < Λ) (h : 9 * Λ * M ^ 2 < 1)
    (hz : q axialAxis = 0) (hs : Real.sin (q transverseAxis) ≠ 0) :
    ∃ a b ka kb : ℝ, 0 < a ∧ a < b ∧ 0 < ka ∧ kb < 0 ∧ |kb| < |ka| ∧
      ∀ x : ℝ, 0 < x → ∀ k, GeneratorAt M Λ x q k ↔
        (x = a ∧ k = ka) ∨ (x = b ∧ k = kb) := by
  obtain ⟨a, b, ha, hac, hcb, _, roots, _, hka, hkb⟩ := subcritical hM hΛ h
  have hab := hac.trans hcb
  have hfa := (roots a ha).mpr (Or.inl rfl)
  have hfb := (roots b (ha.trans hab)).mpr (Or.inr rfl)
  refine ⟨a, b, _, _, ha, hab, hka, hkb, ?_, ?_⟩
  · rw [abs_of_neg hkb, abs_of_pos hka]
    exact half_deriv_comparison hΛ ha hab hfa hfb
  · intro x hx k
    rw [generator_iff hx hz hs, roots x hx]
    constructor
    · rintro ⟨rfl | rfl, e⟩
      · exact Or.inl ⟨rfl, e⟩
      · exact Or.inr ⟨rfl, e⟩
    · rintro (⟨rfl, e⟩ | ⟨rfl, e⟩)
      · exact ⟨Or.inl rfl, e⟩
      · exact ⟨Or.inr rfl, e⟩

/-- At the critical parameter only the degenerate sphere survives. -/
theorem extremal_generator_iff (hM : 0 < M) (hΛ : 0 < Λ) (h : 9 * Λ * M ^ 2 = 1)
    (hr : 0 < r) (hz : q axialAxis = 0) (hs : Real.sin (q transverseAxis) ≠ 0) :
    GeneratorAt M Λ r q κ ↔ r = 3 * M ∧ κ = 0 := by
  obtain ⟨he, _, roots, _, hd⟩ := extremal hM hΛ h
  rw [generator_iff hr hz hs, roots r hr, ← he]
  exact and_congr_right fun e ↦ by rw [e, hd, zero_div]

/-- No positive sonic sphere on this branch above the threshold. -/
theorem supercritical_no_generator (hM : 0 < M) (hΛ : 0 < Λ) (h : 1 < 9 * Λ * M ^ 2)
    (hr : 0 < r) (hz : q axialAxis = 0) (hs : Real.sin (q transverseAxis) ≠ 0) :
    ¬ GeneratorAt M Λ r q κ :=
  fun hg ↦ (supercritical hM hΛ h hr).ne ((generator_iff hr hz hs).mp hg).1

end SKEFTHawking.Kottler
