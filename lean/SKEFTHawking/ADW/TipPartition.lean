import SKEFTHawking.ADW.SharedPlane

/-!
# Isolated partition zeros at full scalar cutoff
-/
namespace SKEFTHawking.ADW.StrictTip
open FiniteGrassmannCoframe FiniteGrassmannDiracBerezin SimplicialSelection
open Filter MeasureTheory
open Polynomial
open scoped Topology Polynomial
noncomputable section
variable {L : Torus} {Ω : Type} [MeasurableSpace Ω]

/-- For the full scalar cutoff, normalization is available throughout each
punctured real neighborhood after shrinking it. Graded interactions do not
affect the unit coefficient of the highest source power. -/
theorem isolated_partition (μ : Measure Ω) [IsProbabilityMeasure μ]
    (q e : Ω → Grassmann L) (hq : ∀ w, q w ∈ grade L 4) (he : ∀ w, e w ∈ grade L 8)
    (cut : ℕ) (hi : ∀ k ≤ 4 * volume L,
      Integrable (SimplicialSelection.coeff q e (fun _ ↦ scalarSource L) 1 cut k) μ)
    (p : ℝ) :
    ∀ᶠ t in 𝓝[≠] p, integrated μ q e (fun _ ↦ scalarSource L) 1 cut (4 * volume L) t ≠ 0 := by
  let n := 4 * volume L
  let c (k : ℕ) : ℂ := (k.factorial : ℂ)⁻¹ *
    ∫ w, SimplicialSelection.coeff q e (fun _ ↦ scalarSource L) 1 cut k w ∂μ
  have cn : c n = 1 := by
    unfold c
    rw [← smul_eq_mul, ← integral_smul]
    have hw (w : Ω) : (n.factorial : ℂ)⁻¹ •
        SimplicialSelection.coeff q e (fun _ ↦ scalarSource L) 1 cut n w = 1 := by
      simpa only [SimplicialSelection.coeff, Pi.one_apply, one_mul, smul_eq_mul, n]
        using leading_source L (hq w) (he w) cut
    simp_rw [hw]
    simp
  let f : ℂ[X] := ∑ k ∈ Finset.range (n+1), C (c k) * X ^ k
  have hn : f.coeff n = 1 := by
    simp [f, finsetSum_coeff, cn]
  have hf : f ≠ 0 := fun h ↦ by simp [h] at hn
  have heval (t : ℝ) : integrated μ q e (fun _ ↦ scalarSource L) 1 cut n t =
      f.eval (t : ℂ) := by
    rw [integral_expansion _ _ _ _ _ _ _ hi]
    simp only [f, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    unfold c
    ring
  have hs : {t : ℝ | f.IsRoot t}.Finite :=
    (finite_setOf_isRoot hf).preimage Complex.ofReal_injective.injOn
  have ho := hs.sdiff.isClosed.isOpen_compl.mem_nhds
    (show p ∈ ({t : ℝ | f.IsRoot t} \ {p})ᶜ by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds ho, self_mem_nhdsWithin] with t ht htp
  rw [heval]
  exact fun h ↦ ht ⟨h, htp⟩

end
end SKEFTHawking.ADW.StrictTip
