import SKEFTHawking.ADW.TipInvariant
import SKEFTHawking.ADW.TipPartition
import SKEFTHawking.ADW.TipControl
import SKEFTHawking.ADW.SimplicialMixedNeighborhood

/-!
# Positivity for probes supported at a single site

Use only the identity and one complete site product inside the algebra of
local invariant pairs. For full scalar cutoff a zero of the partition
function is isolated. If the mixed numerator survives there, the normalized
pairing fails positivity on a punctured interval.

Only the two diagonals and upper mixed entry require coefficient integrability.
For a physical pairing the remaining entry must also be defined.
The action and site are fixed. The assignment on observables need only
preserve one. No invariance of the action under this assignment, membership
in a particular physical algebra, or uniform radius in the volume is claimed.
-/

namespace SKEFTHawking.ADW.StrictTip
open FiniteGrassmannCoframe FiniteGrassmannEvaluation SimplicialSelection SharedPlane
open Filter MeasureTheory
open scoped Topology ComplexOrder
noncomputable section
variable {L : Torus} {Ω : Type} [MeasurableSpace Ω]

/-- Both probes live in the single-site invariant algebra. -/
def tests (x : Site L) : Fin 2 → neutral x := ![1, ⟨probe {x}, probe_mem x⟩]

/-- The two probes are fixed independently of the source value. -/
def pairing (μ : Measure Ω) (q e : Ω → Grassmann L) (x : Site L)
    (Θ : Grassmann L → Grassmann L) (cut : ℕ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j ↦ normalized μ q e (fun _ ↦ scalarSource L)
    (fun _ ↦ Θ (tests x i)) (fun _ ↦ tests x j) cut (4 * volume L) t

/-- A surviving single-site numerator prevents positivity throughout a punctured
source neighborhood, with the normalization proved nonzero at every tested point. -/
theorem punctured (μ : Measure Ω)
    (q e : Ω → Grassmann L) (hq : ∀ w, q w ∈ grade L 4) (he : ∀ w, e w ∈ grade L 8)
    (x : Site L) (Θ : Grassmann L → Grassmann L) (hΘ : Θ 1 = 1) (cut : ℕ) (p : ℝ)
    (hi : ∀ i j : Fin 2, i ≤ j → ∀ k ≤ 4 * volume L, Integrable
      (coeff q e (fun _ ↦ scalarSource L) (fun _ ↦ Θ (tests x i) * tests x j) cut k) μ)
    (hz : integrated μ q e (fun _ ↦ scalarSource L) 1 cut (4 * volume L) p = 0)
    (hn : integrated μ q e (fun _ ↦ scalarSource L) (fun _ ↦ probe {x})
      cut (4 * volume L) p ≠ 0) :
    ∀ᶠ t in 𝓝[≠] p, integrated μ q e (fun _ ↦ scalarSource L) 1 cut (4 * volume L) t ≠ 0 ∧
      ¬ (pairing μ q e x Θ cut t).PosSemidef := by
  letI : NeZero μ := ⟨fun h ↦ hn (by simp [integrated, h])⟩
  have hZ : ∀ k ≤ 4 * volume L, Integrable (coeff q e (fun _ ↦ scalarSource L) 1 cut k) μ := by
    simpa [tests, hΘ, ← Pi.one_def] using hi 0 0 le_rfl
  have hN : ∀ k ≤ 4 * volume L, Integrable (coeff q e (fun _ ↦ scalarSource L)
      (fun _ ↦ probe {x}) cut k) μ := by
    simpa [tests, hΘ] using hi 0 1 (by decide)
  have h := normalized_tip_excludes_near μ q e (fun _ ↦ scalarSource L) x Θ hΘ cut
    (4 * volume L) p hZ hN (hi 1 1 le_rfl) hz hn
  filter_upwards [isolated_partition μ q e hq he cut hZ p,
    h.filter_mono nhdsWithin_le_nhds] with t ht hbad
  refine ⟨ht, ?_⟩
  have eq : (fun i ↦ (tests x i : Grassmann L)) = ![1, probe {x}] := by
    funext i
    fin_cases i <;> rfl
  unfold pairing
  change ¬ (Matrix.of fun i j ↦ normalized μ q e (fun _ ↦ scalarSource L)
    (fun _ ↦ Θ ((fun r ↦ (tests x r : Grassmann L)) i))
    (fun _ ↦ (fun r ↦ (tests x r : Grassmann L)) j) cut (4 * volume L) t).PosSemidef
  rw [eq]
  exact hbad ht

/-- A graded control for every site and every fixed unital assignment.
All four entries are integrals of constant functions. The degree-eight
interaction omits exactly the chosen site. -/
theorem control_punctured (μ : Measure Ω) [IsFiniteMeasure μ] [NeZero μ] (x : Site L)
    (Θ : Grassmann L → Grassmann L) (hΘ : Θ 1 = 1) :
    let cut := ({x}ᶜ : Finset (Site L)).card
    ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      integrated μ 0 (fun _ ↦ away x) (fun _ ↦ scalarSource L) 1 cut (4 * volume L) t ≠ 0 ∧
      ¬ (pairing μ 0 (fun _ ↦ away x) x Θ cut t).PosSemidef := by
  intro cut
  obtain ⟨h0, h1⟩ := away_control x
  apply punctured μ _ _ (fun _ ↦ (grade L 4).zero_mem) (fun _ ↦ away_grade x) x Θ hΘ cut
  · intro i j _ k _
    exact integrable_const _
  · simp only [integrated, inserted, Pi.one_apply, Complex.ofReal_zero, zero_smul,
      nilExp_zero, one_mul, zero_add, cut, h0]
    simp
  · simp only [integrated, inserted, Complex.ofReal_zero, zero_smul,
      nilExp_zero, mul_one, zero_add, cut, h1]
    rw [integral_const, Complex.real_smul, mul_one, Complex.ofReal_ne_zero]
    exact (measureReal_univ_pos (μ := μ)).ne'

end
end SKEFTHawking.ADW.StrictTip
