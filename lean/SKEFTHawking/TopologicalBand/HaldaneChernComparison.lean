import SKEFTHawking.TopologicalBand.HaldaneChernFive
import SKEFTHawking.TopologicalBand.HaldaneChernOne

/-!
# Lattice against continuum for the Haldane model at three masses

The continuum Chern numbers at `t = t₂ = 1`, `φ = π/2` are `-1`, `-1` and `0` at masses `1`, `5`
and `6`. This file states them as Pauli integrals, equates them with the lattice (FHS) integers on
the certifying meshes, and compares them with the `4 × 4` lattice values of `HaldaneWitness`: the
coarse grid agrees at masses `1` and `6` and disagrees at mass `5`.

The `4 × 4` grid has no mesh certificate of its own here. Its agreement at masses `1` and `6` follows
from comparing two proved values, for the three named frames of `HaldaneWitness`.

The sign `-1` belongs to the repository's convention: links are `arg ⟨u(k)|u(k+μ)⟩`, plaquettes run
counterclockwise in the chart `(θ₁, θ₂)`, and the band is the lower one. A Berry connection
`i⟨u|∂u⟩` gives the opposite sign.
-/

namespace SKEFTHawking.TopologicalBand

open Matrix MeasureTheory Set SKEFTHawking.GrapheneBand SKEFTHawking.Topological

/-- The normalized Pauli integral `-(4π)⁻¹ ∫ d · (∂ₓd × ∂ᵧd) / |d|³` of the Haldane field at
`t = t₂ = 1`, `φ = π/2` over one period of the momentum chart. -/
noncomputable def haldanePauliChern (m : ℝ) : ℝ :=
  -((4 * Real.pi)⁻¹) * ∫ p in Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Ioc (0 : ℝ) (2 * Real.pi),
    haldaneD 1 1 (Real.pi / 2) m p ⬝ᵥ
      ((fun i => deriv (fun x => haldaneD 1 1 (Real.pi / 2) m (x, p.2) i) p.1) ⨯₃
        (fun i => deriv (fun y => haldaneD 1 1 (Real.pi / 2) m (p.1, y) i) p.2)) /
      Real.sqrt (dNormSq (haldaneD 1 1 (Real.pi / 2) m p)) ^ 3

/-! ## The gap is open on the whole chart -/

theorem haldaneD_one_ne_zero (p : ℝ × ℝ) : haldaneD 1 1 (Real.pi / 2) 1 p ≠ 0 := by
  simpa using haldaneTablesOne_accepted.field_ne_zero (by decide) p

theorem haldaneD_five_ne_zero (p : ℝ × ℝ) : haldaneD 1 1 (Real.pi / 2) 5 p ≠ 0 := by
  simpa using haldaneTablesFive_accepted.field_ne_zero (by decide) p

theorem haldaneD_six_ne_zero (p : ℝ × ℝ) : haldaneD 1 1 (Real.pi / 2) 6 p ≠ 0 := by
  simpa using haldaneTablesSix_accepted.field_ne_zero (by decide) p

/-! ## The continuum values as Pauli integrals -/

/-- The Haldane lower band at mass one has continuum Chern number minus one. -/
theorem haldanePauliChern_one : haldanePauliChern 1 = -1 := by
  have h := haldaneAnalyticChern_eq_pauli_integral (m := 1) (by simpa using haldaneD_one_ne_zero)
  rw [haldaneAnalyticChern_one, Rat.cast_one] at h
  exact h.symm

/-- The Haldane lower band at mass five has continuum Chern number minus one. -/
theorem haldanePauliChern_five : haldanePauliChern 5 = -1 := by
  have h := haldaneAnalyticChern_eq_pauli_integral (m := 5) (by simpa using haldaneD_five_ne_zero)
  rw [haldaneAnalyticChern_five, Rat.cast_ofNat] at h
  exact h.symm

/-- The Haldane lower band at mass six has continuum Chern number zero. -/
theorem haldanePauliChern_six : haldanePauliChern 6 = 0 := by
  have h := haldaneAnalyticChern_eq_pauli_integral (m := 6) (by simpa using haldaneD_six_ne_zero)
  rw [haldaneAnalyticChern_six, Rat.cast_ofNat] at h
  exact h.symm

/-! ## Lattice values on the certifying meshes -/

/-- Every lower-band frame sampling the mass-one field on the `6 × 6` mesh has lattice Chern
number minus one, the continuum value. -/
theorem blochLatticeChern_haldane_one (F : BlochLowerBandFrame 6 6)
    (hF : F.dField = haldaneTorusField 6 1) :
    blochLatticeChern F.toAdmissibleBandFrame = -1 := by
  have h := haldaneTablesOne_accepted.analyticChern_eq F hF
  rw [haldaneAnalyticChern_one] at h
  exact_mod_cast h.symm

/-- Every lower-band frame sampling the mass-five field on the `18 × 18` mesh has lattice Chern
number minus one, the continuum value. -/
theorem blochLatticeChern_haldane_five (F : BlochLowerBandFrame 18 18)
    (hF : F.dField = haldaneTorusField 18 5) :
    blochLatticeChern F.toAdmissibleBandFrame = -1 := by
  have h := haldaneTablesFive_accepted.analyticChern_eq F hF
  rw [haldaneAnalyticChern_five] at h
  exact_mod_cast h.symm

/-- Every lower-band frame sampling the mass-six field on the `10 × 10` mesh has lattice Chern
number zero, the continuum value. -/
theorem blochLatticeChern_haldane_six (F : BlochLowerBandFrame 10 10)
    (hF : F.dField = haldaneTorusField 10 6) :
    blochLatticeChern F.toAdmissibleBandFrame = 0 := by
  have h := haldaneTablesSix_accepted.analyticChern_eq F hF
  rw [haldaneAnalyticChern_six] at h
  exact_mod_cast h.symm

/-! The same results as equalities between the lattice integer and the continuum integral. -/

/-- **Lattice equals continuum at mass one** on the `6 × 6` mesh. -/
theorem haldane_lattice_eq_continuum_one (F : BlochLowerBandFrame 6 6)
    (hF : F.dField = haldaneTorusField 6 1) :
    (blochLatticeChern F.toAdmissibleBandFrame : ℝ) = haldanePauliChern 1 := by
  rw [blochLatticeChern_haldane_one F hF, haldanePauliChern_one]
  norm_num

/-- **Lattice equals continuum at mass five** on the `18 × 18` mesh. -/
theorem haldane_lattice_eq_continuum_five (F : BlochLowerBandFrame 18 18)
    (hF : F.dField = haldaneTorusField 18 5) :
    (blochLatticeChern F.toAdmissibleBandFrame : ℝ) = haldanePauliChern 5 := by
  rw [blochLatticeChern_haldane_five F hF, haldanePauliChern_five]
  norm_num

/-- **Lattice equals continuum at mass six** on the `10 × 10` mesh. -/
theorem haldane_lattice_eq_continuum_six (F : BlochLowerBandFrame 10 10)
    (hF : F.dField = haldaneTorusField 10 6) :
    (blochLatticeChern F.toAdmissibleBandFrame : ℝ) = haldanePauliChern 6 := by
  rw [blochLatticeChern_haldane_six F hF, haldanePauliChern_six]
  norm_num

/-! Such frames exist, so the statements above are not vacuous. -/

theorem exists_haldaneFrame_one :
    ∃ F : BlochLowerBandFrame 6 6, F.dField = haldaneTorusField 6 1 :=
  exists_haldaneFrame_of_mesh_receipts (haldaneTablesOne_accepted.admits (by decide))

theorem exists_haldaneFrame_five :
    ∃ F : BlochLowerBandFrame 18 18, F.dField = haldaneTorusField 18 5 :=
  exists_haldaneFrame_of_mesh_receipts (haldaneTablesFive_accepted.admits (by decide))

theorem exists_haldaneFrame_six :
    ∃ F : BlochLowerBandFrame 10 10, F.dField = haldaneTorusField 10 6 :=
  exists_haldaneFrame_of_mesh_receipts (haldaneTablesSix_accepted.admits (by decide))

/-! ## The `4 × 4` grid -/

/-- The `4 × 4` field of `HaldaneWitness` samples the chart field whose Pauli integral is taken
above, so the comparisons below concern one model. -/
theorem haldaneD44_eq_haldaneTorusField (m : ℚ) : haldaneD44 m = haldaneTorusField 4 m := by
  funext k
  unfold haldaneD44 haldaneTorusField
  congr 1
  ext <;> simp only [bzPoint, bzPhase, haldaneChartVertex, haldaneChartCenter,
    haldaneVertexPhase] <;> push_cast <;> ring

/-- At mass one the `4 × 4` lattice value equals the continuum Chern number. -/
theorem haldane_four_grid_eq_continuum_one :
    (blochLatticeChern haldaneFrameTopo.toAdmissibleBandFrame : ℝ) = haldanePauliChern 1 := by
  rw [haldaneFrame_latticeChern_eq_neg_one, haldanePauliChern_one]
  norm_num

/-- At mass six the `4 × 4` lattice value equals the continuum Chern number. -/
theorem haldane_four_grid_eq_continuum_six :
    (blochLatticeChern haldaneFrameTrivial.toAdmissibleBandFrame : ℝ) = haldanePauliChern 6 := by
  rw [haldane_trivial_phase_chern_zero, haldanePauliChern_six]
  norm_num

/-- **A coarse grid gives the wrong invariant.** At mass five the lower band is gapped on the
whole chart and the `4 × 4` frame samples it, yet its lattice value differs from the continuum Chern
number. -/
theorem haldane_four_grid_ne_continuum_five :
    (∀ p, haldaneD 1 1 (Real.pi / 2) 5 p ≠ 0) ∧ haldaneFrame5.dField = haldaneTorusField 4 5 ∧
      (blochLatticeChern haldaneFrame5.toAdmissibleBandFrame : ℝ) ≠ haldanePauliChern 5 := by
  have hField := haldaneD44_eq_haldaneTorusField 5
  rw [Rat.cast_ofNat] at hField
  refine ⟨haldaneD_five_ne_zero, hField, ?_⟩
  rw [haldane_massInversion_not_sufficient_at_N4.2, haldanePauliChern_five]
  norm_num

end SKEFTHawking.TopologicalBand
