import SKEFTHawking.CondensationGravityRatio
import SKEFTHawking.LinearizedEFE
import Mathlib

/-!
# The coefficient of the induced Newton constant in the gapped phase of the mass-gap model

`LinearizedEFE` writes the emergent Newton constant as `α` times its ungapped value and states three
conditions on `α` as a function of `x = G/G_c`: it is positive for `x > 1`
(`H_VergelesPositivity`), tends to `0` as `x → 1⁺` (`H_CriticalLimitCollapse`) and tends to `1` as
`x → ∞` (`H_DeepGapReducesToAdler`).

In the model of `CondensationGravityRatio`, where the gap is a mass, `α x = x` for every `x > 1`
(`gappedCoefficient_eq`). The first condition holds. The other two fail
(`not_criticalLimitCollapse`, `not_deepGapReducesToAdler`).

Scope: that of `CondensationGravityRatio`. The gap is constant and fluctuations are neglected. The
energy of the gap and the curvature term use the same proper-time regulator, and there is no bare
Einstein-Hilbert term. For a sharp cutoff the gap reaches the cutoff at `x ≈ 6.7`, so the statement
at large `x` is about the regulated model and depends on the regulator. The graviton two-point
function of the full model is not computed, so its limits are not decided here.
-/

noncomputable section

open Real Filter Topology Set

namespace SKEFTHawking.GappedPhaseCoefficient

open CondensationGravityRatio LinearizedEFE

/-- The induced Newton constant at the gap `C x`, divided by its value without a gap. -/
def gappedCoefficient (ρ : ℝ → ℝ) (n : ℝ) (C : ℝ → ℝ) : AlphaADWFunction :=
  fun x => newtonG ρ n (C x) / newtonG ρ n 0

/-- `C x` is a state of lowest energy at the coupling `x G_c`, for every `x > 1`. -/
def IsGroundState (ρ : ℝ → ℝ) (n : ℝ) (C : ℝ → ℝ) : Prop :=
  ∀ x, 1 < x → ∀ y, potential ρ n (x * criticalG n (moment ρ)) (C x)
    ≤ potential ρ n (x * criticalG n (moment ρ)) y

variable {ρ : ℝ → ℝ} {n : ℝ} {C : ℝ → ℝ}

/-- Such a choice of ground states exists. -/
theorem exists_isGroundState (hρ : ∀ s > 0, 0 ≤ ρ s) (hM : 0 < moment ρ) (hn : 0 < n) :
    ∃ C, IsGroundState ρ n C := by
  have hc : 0 < criticalG n (moment ρ) := by have := pi_pos; unfold criticalG; positivity
  have h : ∀ x : ℝ, ∃ c, 1 < x → ∀ y, potential ρ n (x * criticalG n (moment ρ)) c
      ≤ potential ρ n (x * criticalG n (moment ρ)) y := by
    intro x
    by_cases hx : 1 < x
    · obtain ⟨c, hc'⟩ := exists_gapped_minimum hρ hM hn (lt_mul_of_one_lt_left hc hx)
      exact ⟨c, fun _ => hc'.2.2⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose C hC using h
  exact ⟨C, hC⟩

/-- **The coefficient equals the coupling ratio** `x = G/G_c` everywhere above the threshold. -/
theorem gappedCoefficient_eq (hρ : ∀ s > 0, 0 ≤ ρ s) (hM : 0 < moment ρ) (hn : 0 < n)
    (hC : IsGroundState ρ n C) {x : ℝ} (hx : 1 < x) : gappedCoefficient ρ n C x = x := by
  have hπ := pi_pos
  have hc : 0 < criticalG n (moment ρ) := by unfold criticalG; positivity
  have h := (newtonG_eq_of_minimum hρ hM hn (lt_mul_of_one_lt_left hc hx) (hC x hx)).2
  rw [gappedCoefficient, h, newtonG_zero_eq]
  field_simp

theorem positivity (hρ : ∀ s > 0, 0 ≤ ρ s) (hM : 0 < moment ρ) (hn : 0 < n)
    (hC : IsGroundState ρ n C) : H_VergelesPositivity (gappedCoefficient ρ n C) := by
  intro x hx
  rw [gappedCoefficient_eq hρ hM hn hC hx]
  linarith

/-- The coefficient tends to `1` at the threshold. -/
theorem tendsto_threshold (hρ : ∀ s > 0, 0 ≤ ρ s) (hM : 0 < moment ρ) (hn : 0 < n)
    (hC : IsGroundState ρ n C) : Tendsto (gappedCoefficient ρ n C) (𝓝[>] 1) (𝓝 1) :=
  (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
    (eventually_nhdsWithin_of_forall fun _ hx => (gappedCoefficient_eq hρ hM hn hC hx).symm)

/-- **The coefficient does not vanish at the threshold.** -/
theorem not_criticalLimitCollapse (hρ : ∀ s > 0, 0 ≤ ρ s) (hM : 0 < moment ρ) (hn : 0 < n)
    (hC : IsGroundState ρ n C) : ¬ H_CriticalLimitCollapse (gappedCoefficient ρ n C) :=
  fun h => one_ne_zero (tendsto_nhds_unique (tendsto_threshold hρ hM hn hC) h)

/-- **The coefficient grows without bound**, so it does not tend to `1` deep in the gapped phase. -/
theorem not_deepGapReducesToAdler (hρ : ∀ s > 0, 0 ≤ ρ s) (hM : 0 < moment ρ) (hn : 0 < n)
    (hC : IsGroundState ρ n C) : ¬ H_DeepGapReducesToAdler (gappedCoefficient ρ n C) := by
  have h : Tendsto (gappedCoefficient ρ n C) atTop atTop :=
    tendsto_id.congr' ((eventually_gt_atTop 1).mono fun _ hx =>
      (gappedCoefficient_eq hρ hM hn hC hx).symm)
  exact not_tendsto_nhds_of_tendsto_atTop h 1

/-- For the sharp cutoff and `N` two-component fermions, the Newton constant at the gap `C x` is
`LinearizedEFE.G_N_emerg_at_coupling` evaluated with `gappedCoefficient`. -/
theorem newtonG_eq_emerg_at_coupling {N Λ : ℝ} (hN : 0 < N) (hΛ : 0 < Λ) (x : ℝ) :
    newtonG (sharp Λ) (2 * N) (C x)
      = G_N_emerg_at_coupling Λ N (gappedCoefficient (sharp Λ) (2 * N) C) x := by
  have h : newtonG (sharp Λ) (2 * N) 0 = G_N_sakharov Λ N := by
    rw [newtonG_sharp (by positivity) hΛ]
    unfold InducedNewtonConstant.inducedG G_N_sakharov; field_simp
  have h0 : G_N_sakharov Λ N ≠ 0 := by unfold G_N_sakharov; positivity
  unfold G_N_emerg_at_coupling gappedCoefficient
  rw [h, div_mul_cancel₀ _ h0]

end SKEFTHawking.GappedPhaseCoefficient
