import SKEFTHawking.MajoranaRung
import SKEFTHawking.MajoranaRungSMG
import SKEFTHawking.NeutrinoMixing
import SKEFTHawking.EWBaryogenesisChiralityWall
import SKEFTHawking.HiddenSectorMixedCharge
import SKEFTHawking.BHThermodynamicsFourLaws
import SKEFTHawking.FLRWDynamics
import SKEFTHawking.LinearizedEFE
import SKEFTHawking.SMGClassification
import SKEFTHawking.BBN
import SKEFTHawking.QuasiOneDReduction
import SKEFTHawking.MajoranaRungDecoupling
import SKEFTHawking.EinsteinCartanExtension
import SKEFTHawking.NonlinearEFE

/-!
# What the named hypotheses assume

A named hypothesis is useful only if some data satisfy it, some data violate it, and it says what
its name says. This module proves these facts for hypotheses that papers use, where the defining
modules do not already have them.

* **Weaker than described.** `H_MR_FromADWSubstrate_BCS_LNV` has a free coupling for each
  generation, so it only bounds the masses (`MajoranaRung.MR_BCS_form_iff`).
* **False at the model's own benchmark.** `H_KLRS_SM_Crossover` fails for `smBenchmarkParams`
  (`klrs_fails_at_benchmark`). It is a condition on one leading-order coefficient, and the Higgs
  mass does not occur in it. `EWBaryogenesisChiralityWall.H_LatticeEndpoint` states the lattice
  result with the Higgs mass.
* **Free function or number.** `H_MixedChannelZ16Cancels` holds for every hidden sector with a
  suitable indexing (`exists_indexing_cancels`), and fails with another
  (`exists_indexing_not_cancels`). `H_RegimePartition` constrains a number that is not tied to the
  black hole (`exists_regimePartition`). `H_VacuumStableUnderRG` has a free lower bound and holds for
  every parameter set (`vacuumStable_self`).
* **Only a bound.** `H_MR_FromSMGGap` says that the masses are at most the cutoff
  (`MR_smg_form_iff`).
* **One equation.** For positive parameters and nonzero density, the matching hypothesis of the
  nonlinear field equations holds exactly at `α = 1` (`nonlinearEFE_iff`). The Einstein-Cartan
  hypothesis implies `α = 1` (`einsteinCartan_alpha_eq_one`) and also needs the torsion bound, which
  fails for a low cutoff (`not_einsteinCartan`).
* **Satisfiable.** Examples for the mixing-angle, dark-energy, dimension-five and adiabatic
  hypotheses, and failing examples where these were missing.
-/

namespace SKEFTHawking.HypothesisAudit

open Real

/-! ## Heavy Majorana masses -/

open MajoranaRung

/-- One coupling for all generations makes the three masses equal, so the hypothesis has one for
    each. -/
theorem masses_eq_of_shared_coupling {m : MajoranaRungData} {Λ g : ℝ}
    (h : ∀ i, m.M_R i = Λ * exp (-1 / (2 * (g - 1)))) (i j : Fin 3) : m.M_R i = m.M_R j := by
  rw [h i, h j]

/-- The hypothesis is satisfiable with three different masses. -/
theorem exists_mr_bcs : ∃ m : MajoranaRungData, H_MR_FromADWSubstrate_BCS_LNV m 4 1 ∧
    Function.Injective m.M_R := by
  refine ⟨⟨fun i => (i : ℝ) + 1, fun i => by positivity⟩,
    (MR_BCS_form_iff (by norm_num)).2 ⟨one_ne_zero, fun i => ?_⟩, fun i j h => ?_⟩
  · fin_cases i <;> norm_num
  · exact Fin.ext (by exact_mod_cast add_right_cancel h)

/-! ## Neutrino mixing -/

open NeutrinoMixing

/-- Equal rows two and three are possible for a unitary matrix, so the hypothesis is satisfiable.
    The example mixes the last two states maximally. -/
theorem exists_exact_substrate : ∃ V : PMNSMatrix, H_PMNSAnglesFromExactSubstrate V := by
  have h2 : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, mul_self_sqrt (by norm_num)]
    norm_num
  refine ⟨⟨!![1, 0, 0; 0, ((√2 : ℝ) : ℂ)⁻¹, ((√2 : ℝ) : ℂ)⁻¹;
      0, ((√2 : ℝ) : ℂ)⁻¹, -((√2 : ℝ) : ℂ)⁻¹], ?_⟩, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply, h2] <;> norm_num
  · intro i
    fin_cases i <;> simp [NeutrinoMixing.get]

/-! ## The electroweak transition -/

open EWPhaseTransition EWBaryogenesisChiralityWall

/-- The hypothesis fails for the module's Standard Model benchmark, whose cubic coefficient is
    positive. -/
theorem klrs_fails_at_benchmark : ¬ H_KLRS_SM_Crossover smBenchmarkParams := by
  unfold H_KLRS_SM_Crossover IsCrossoverEW smBenchmarkParams
  norm_num [smCubicCoefficient]

/-- It holds for parameters without a cubic term. -/
theorem exists_klrs : ∃ p, H_KLRS_SM_Crossover p :=
  ⟨{ smBenchmarkParams with cubic_coeff := 0, cubic_coeff_nonneg := le_rfl }, rfl⟩

/-! ## The mixed hidden sector -/

/-- For every hidden sector some indexing gives cancellation. The hypothesis has content only for
    an indexing that is fixed first. -/
theorem exists_indexing_cancels (h : MixedChargeHiddenSector) :
    ∃ φ, H_MixedChannelZ16Cancels φ h := ⟨fun _ => 3, show (13 + 3 : ZMod 16) = 0 by decide⟩

theorem exists_indexing_not_cancels (h : MixedChargeHiddenSector) :
    ∃ φ, ¬ H_MixedChannelZ16Cancels φ h := ⟨fun _ => 0, show ¬ (13 + 0 : ZMod 16) = 0 by decide⟩

/-! ## The regime partition of black holes -/

open BHThermodynamicsFourLaws

/-- Every black hole and every set of couplings satisfies the hypothesis with a suitable evaporation
    rate, because the rate is a free number. -/
theorem exists_regimePartition (b : BHData) (p : ADWParams) :
    ∃ T r δ, H_RegimePartition b p T r δ := by
  refine ⟨1, b.M - M_c p, _, ?_, one_pos, fun h => sub_pos.2 h, fun h => sub_neg.2 h, rfl⟩
  have := p.α_pos; have := p.Λ_pos; have := p.N_pos
  unfold M_c
  positivity

/-- The hypothesis can fail: above `M_c` a nonpositive rate violates it. -/
theorem not_regimePartition {b : BHData} {p : ADWParams} (h : M_c p < b.M) {r : ℝ} (hr : r ≤ 0)
    (T δ : ℝ) : ¬ H_RegimePartition b p T r δ := fun H => (H.evap_dT_dt_above h).not_ge hr

/-! ## Field-equation matching -/

/-- The nonlinear matching hypothesis holds exactly at `α = 1`, for a nonzero density. -/
theorem nonlinearEFE_iff {Λ N ρ α : ℝ} (hΛ : 0 < Λ) (hN : 0 < N) (hρ : ρ ≠ 0) (hα : 0 < α) :
    NonlinearEFE.H_NonlinearEFEHolds Λ N ρ α ↔ α = 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra h1
    exact NonlinearEFE.perturbed_alpha_not_H_NonlinearEFEHolds hΛ hN hρ hα h1 h
  · rintro rfl
    exact NonlinearEFE.dirac_H_NonlinearEFEHolds_at_alpha_one Λ N ρ

/-- The Einstein-Cartan matching hypothesis forces `α = 1`. -/
theorem einsteinCartan_alpha_eq_one {Λ N α : ℝ} (hΛ : 0 < Λ) (hN : 0 < N)
    (h : EinsteinCartanExtension.H_EinsteinCartanExtensionHolds Λ N α) : α = 1 := by
  by_contra h1
  exact EinsteinCartanExtension.perturbed_alpha_not_H_EinsteinCartanExtensionHolds hΛ hN h1 h

/-! ## The response function of the linearized equations -/

open LinearizedEFE

theorem not_criticalLimitCollapse : ¬ H_CriticalLimitCollapse fun _ => 1 := fun h =>
  one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (α := ℝ)) h)

theorem not_deepGapReducesToAdler : ¬ H_DeepGapReducesToAdler fun _ => 0 := fun h =>
  zero_ne_one (tendsto_nhds_unique (tendsto_const_nhds (α := ℝ)) h)

/-! ## Dark energy, nucleosynthesis, decoupling and quasi-one-dimensional flow -/

/-- A predictor that returns the measured central values satisfies the hypothesis, so it does not
    test the dynamics by itself. -/
theorem exists_desiCompatible : ∃ pred, FLRWDynamics.H_DESICompatibility pred 1 1 1 := by
  refine ⟨fun _ _ _ => (FLRWDynamics.w_0_DESI, FLRWDynamics.w_a_DESI), ?_⟩
  unfold FLRWDynamics.H_DESICompatibility
  norm_num

/-- The conformance record is a structure of numbers with bounds. An empty contribution has one. -/
theorem nonempty_bbnConformance : Nonempty BBN.H_BBN_Conformance :=
  ⟨⟨0, 0, 0, by unfold BBN.Ω_B_h2_sigma; norm_num, by unfold BBN.N_eff_2sigma_slack; norm_num,
    by norm_num⟩⟩

theorem exists_decouplingDim5 (s : MajoranaRungDecoupling.SubstrateData) :
    ∃ f, MajoranaRungDecoupling.H_DecouplingBoundDim5_LNV f s 1 := by
  refine ⟨fun _ => 0, one_ne_zero, fun E hE => ?_⟩
  have h1 := hE.posE; have h2 := hE.posΛ
  simp only [abs_zero, MajoranaRungDecoupling.naturalC]
  positivity

/-- The adiabatic bound can fail. -/
theorem not_adiabaticRegimeCorrection :
    ¬ QuasiOneDReduction.H_AdiabaticRegimeCorrection 1 1 1 1 3 1 := by
  intro h
  have := h one_pos one_pos one_pos one_pos one_pos
  norm_num at this

/-- The adiabatic bound holds when the leading temperature is exact. -/
theorem adiabaticRegimeCorrection_exact (κ c l C T : ℝ) :
    QuasiOneDReduction.H_AdiabaticRegimeCorrection κ c l C T T := by
  intro h1 h2 h3 h4 _
  simp only [sub_self, abs_zero, zero_div]
  positivity

/-! ## Symmetric mass generation -/

/-- The record named a conjecture can be built for every anomaly-free symmetry class, so it does
    not assert that an interface exists. -/
theorem exists_gappedInterfaceConjecture (d : SMGSymmetryData) (h : d.anomaly_free) :
    ∃ c : GappedInterfaceConjecture, c.smg_data = d :=
  ⟨⟨d, h, 1, one_pos, 0, ⟨rfl, le_rfl⟩, 0, rfl⟩, rfl⟩

/-- Every type has a `HasSpectralGap` instance, because the gap is a free number. -/
theorem nonempty_hasSpectralGap (α : Type*) : Nonempty (HasSpectralGap α) :=
  ⟨⟨1, one_pos, 1, rfl, 1, one_pos, le_rfl⟩⟩

/-! ## Further hypotheses that papers name -/

/-- The mass hypothesis of the symmetric-mass-generation form says only that the masses are at most the
    cutoff. -/
theorem MR_smg_form_iff {m : MajoranaRungData} {Λ : ℝ} (hΛ : 0 < Λ) :
    MajoranaRungSMG.H_MR_FromSMGGap m Λ ↔ ∀ i, m.M_R i ≤ Λ :=
  ⟨MajoranaRungSMG.M_R_le_substrate_under_SMG_form m Λ hΛ, fun h i =>
    ⟨m.M_R i / Λ, div_pos (m.M_R_pos i) hΛ, (div_le_one hΛ).2 (h i), by field_simp⟩⟩

/-- The lower bound in the vacuum-stability hypothesis is a free number, not the result of a running
    coupling, so every parameter set satisfies the hypothesis with its own coupling. -/
theorem vacuumStable_self (p : EWPhaseTransition.EWFiniteTParams) :
    EWPhaseTransition.H_VacuumStableUnderRG p p.lam :=
  ⟨le_rfl, p.lam_pos⟩

/-- The positivity hypothesis can fail. -/
theorem not_vergelesPositivity : ¬ LinearizedEFE.H_VergelesPositivity fun _ => 0 :=
  fun h => lt_irrefl _ (h 2 (by norm_num))

/-- The pointlike limit is satisfiable. -/
theorem exists_bilocalPointlikeLimit : ∃ b, BHLGaugeEmbedding.H_BilocalPointlikeLimit b :=
  ⟨⟨1, 1, one_pos, one_pos⟩, by
    unfold BHLGaugeEmbedding.H_BilocalPointlikeLimit BHLGaugeEmbedding.bilocalDilution
    norm_num⟩

/-- The dimension-six bound can fail, whenever an energy of 80 GeV is in the decoupling regime. -/
theorem not_decouplingBoundDim6 (s : MajoranaRungDecoupling.SubstrateData)
    (h : MajoranaRungDecoupling.DecouplingRegime 80 s.Λ_ADW) :
    ¬ MajoranaRungDecoupling.H_DecouplingBoundDim6
      (fun E => MajoranaRungDecoupling.naturalC s * (E / s.Λ_ADW) ^ 2 + 1) s := fun H => by
  have := (le_abs_self _).trans (H 80 h)
  linarith

/-- `α = 1` is not sufficient for the Einstein-Cartan hypothesis. -/
theorem not_einsteinCartan : ∃ Λ N : ℝ, 0 < Λ ∧ 0 < N ∧
    ¬ EinsteinCartanExtension.H_EinsteinCartanExtensionHolds Λ N 1 := by
  refine ⟨1 / 10 ^ 5, 1, by norm_num, one_pos, fun h => ?_⟩
  have h3 := h.2.2
  have hpi := Real.pi_gt_three
  unfold EinsteinCartanExtension.torsionAtCosmologicalBackground
    EinsteinCartanExtension.torsionAmplitude
    EinsteinCartanExtension.torsionBoundKostelecky
    EinsteinCartanExtension.cosmologicalSpinDensityGeV3 at h3
  simp only [MicroscopicCoefficientMatch.gNMicroscopic, HeatKernelExpansion.G_N_from_a2] at h3
  norm_num at h3
  nlinarith

end SKEFTHawking.HypothesisAudit
