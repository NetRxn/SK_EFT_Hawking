import SKEFTHawking.LDP.CramerTheorem

/-!
# Phase 6o Wave 3b.LDP-β.1: Cramér lower bound via Esscher tilting

`IsCramerLowerBoundEsscher ν I` is the open-set half of Cramér's theorem for a law `ν` on `ℝ`, as a
property of a candidate rate `I`: for the mean of `n` independent copies and every open `G`,

    liminf (1/n) log P(S_n / n ∈ G) ≥ - inf_G I .

It holds for the Legendre transform of the cumulant generating function of `ν` when all exponential
moments are finite (`wave_3b_ldp_beta_1_cramerLowerBound_closure`), and then it holds for `I`
exactly when `I` is at least that function at every point (`isCramerLowerBoundEsscher_iff`). So the
property alone does not identify the rate: larger functions, for example the constant `∞`, have it
too. The rate is identified by the full principle `HasLDP` (`hasLDP_meanLaw`, `HasLDP.unique`).

The proof by tilting is in `SKEFTHawking.LDP.CramerTheorem`.

## Sources

* H. Cramér, Actualités Sci. Indust. 736, 5 (1938).
* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer 1998,
  Theorem 2.2.3.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace SKEFTHawking.LDP

/-- The open-set half of Cramér's theorem for the law `ν`, with candidate rate `I`: the probability
that the mean of `n` independent copies lies in an open set `G` decays at exponential rate at most
`inf_G I`. -/
def IsCramerLowerBoundEsscher (ν : Measure ℝ) (I : ℝ → ℝ≥0∞) : Prop :=
  ∀ G : Set ℝ, IsOpen G → -((⨅ x ∈ G, I x : ℝ≥0∞) : EReal) ≤
    liminf (fun n : ℕ => ((((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (meanLaw ν n G)) atTop

/-- **The Cramér lower bound** holds with the Legendre transform of the cumulant generating
function, for every law on `ℝ` with finite exponential moments. -/
theorem wave_3b_ldp_beta_1_cramerLowerBound_closure {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hexp : ∀ t, Integrable (fun x => Real.exp (t * x)) ν) :
    IsCramerLowerBoundEsscher ν fun x => (cramerRate id ν x).toENNReal :=
  (hasLDP_meanLaw hexp).lower_bound

/-- **The Cramér rate is the least function with the lower bound.** -/
theorem isCramerLowerBoundEsscher_iff {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hexp : ∀ t, Integrable (fun x => Real.exp (t * x)) ν) {I : ℝ → ℝ≥0∞} :
    IsCramerLowerBoundEsscher ν I ↔ ∀ x, cramerRate id ν x ≤ I x := by
  have hJ := hasLDP_meanLaw hexp
  have hcoe (x : ℝ) : ((cramerRate id ν x).toENNReal : EReal) = cramerRate id ν x :=
    EReal.coe_toENNReal (cramerRate_nonneg _ _)
  constructor
  · intro h x
    rw [← hcoe, EReal.coe_ennreal_le_coe_ennreal_iff]
    refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
    obtain ⟨C, hCx, hCc, hCJ⟩ := exists_mem_nhds_isClosed_subset
      ((hJ.lowerSemicontinuous.isOpen_preimage a).mem_nhds ha)
    have h1 : -(I x : EReal) ≤ -((⨅ y ∈ interior C, I y : ℝ≥0∞) : EReal) :=
      EReal.neg_le_neg_iff.2 <| EReal.coe_ennreal_le_coe_ennreal_iff.2 <|
        biInf_le _ (mem_interior_iff_mem_nhds.2 hCx)
    have h2 := (h1.trans (h _ isOpen_interior)).trans (liminf_le_liminf
      (.of_forall fun n => mul_log_mono (n : ℝ≥0)⁻¹ (measure_mono (interior_subset (s := C)))))
    have h3 := (h2.trans liminf_le_limsup).trans (hJ.upper_bound C hCc)
    exact (le_iInf₂ fun y hy => (hCJ hy).le).trans
      (EReal.coe_ennreal_le_coe_ennreal_iff.1 (EReal.neg_le_neg_iff.1 h3))
  · intro h G hG
    refine le_trans ?_ (hJ.lower_bound G hG)
    rw [EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact iInf₂_mono fun x _ => EReal.coe_ennreal_le_coe_ennreal_iff.1 ((hcoe x).trans_le (h x))

/-- The lower bound for a fair coin, with its rate `log 2 - H(x)` on `[0, 1]` and `∞` elsewhere. -/
theorem isCramerLowerBoundEsscher_witness :
    IsCramerLowerBoundEsscher (coinLaw (1 / 2)) fun x =>
      if x ∈ Icc (0 : ℝ) 1 then ENNReal.ofReal (Real.log 2 - Real.binEntropy x) else ∞ :=
  hasLDP_fair_coin.lower_bound

end SKEFTHawking.LDP
