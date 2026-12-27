import Mathlib
import SKEFTHawking.Basic
import SKEFTHawking.EWPhaseTransition
import SKEFTHawking.Z16AnomalyComputation
import SKEFTHawking.SMFermionData
import SKEFTHawking.GaugingStep
import SKEFTHawking.ChiralityWallMaster

/-!
# Electroweak baryogenesis and the ℤ₁₆ anomaly

Two separate conditions on the Standard Model, and their conjunction.

1. **The transition.** Standard electroweak baryogenesis needs a strong first-order transition. The
   lattice finds no transition at the measured Higgs mass (`H_LatticeEndpoint`), and the leading-order
   potential gives one that is too weak (`EWPhaseTransition.sm_benchmark_not_viable`,
   `ElectroweakTransitionStrength.lam_lt_of_strong`). This is the reason that the standard scenario
   fails. It holds with and without right-handed neutrinos.
2. **The anomaly.** The class of the fermion content in ℤ₁₆ is a mixed anomaly between gravity and the
   discrete ℤ₄ symmetry `X = 5(B−L) − 4Y`. It has to vanish if that symmetry is gauged. Three
   generations have `45 ≠ 0`, and with three right-handed neutrinos `48 = 0`. Gauging ℤ₄ is an
   assumption that goes beyond the Standard Model.

The anomaly is not a reason against baryogenesis. If ℤ₄ is a global symmetry the Standard Model is
consistent, and its sphaleron rate has been computed on the lattice, in an effective theory of the
gauge and Higgs fields (D'Onofrio, Rummukainen and Tranberg, arXiv:1404.3565). `EWBGViable` is the conjunction of the two
conditions, so the theorems that use an uncancelled anomaly follow from its first part by definition.

## Module structure

- §1: Sphaleron suppression structural form (`sphaleronSuppression`)
  + sphaleron-decoupling predicate
- §2: the anomaly condition `WallIntact` / `WallCracked` over `ZMod 16`
- §3: the conjunction `EWBGViable`
- §4: consequences of the two parts
- §5: Standard Model benchmark and `H_KLRS_SM_Crossover`
- §6: the lattice endpoint as a hypothesis about the full theory

## References

- Cohen, Kaplan, Nelson, "Electroweak baryogenesis," Annu. Rev.
  Nucl. Part. Sci. 43, 27 (1993) — sphaleron decoupling threshold
- Kajantie, Laine, Rummukainen, Shaposhnikov, "Is there a hot
  electroweak phase transition at m_H ≳ m_W?", PRL 77, 2887 (1996)
  — no transition for m_H above about 80 GeV
- Csikor, Fodor, Heitger, "Endpoint of the hot electroweak phase
  transition," PRL 82, 21 (1999) — endpoint at m_H = 72.4 ± 1.7 GeV
- Phase 5z.3 `EWPhaseTransition.lean` — `IsFirstOrderEW`,
  `IsBaryogenesisViable`, `crossover_excludes_baryogenesis`
- Phase 5e `Z16AnomalyComputation.lean` — `three_gen_anomalous`,
  `sm_anomaly_with_nu_R`
- Phase 5p `GaugingStep.lean` — `gauging_requires_z16_cancellation`
- Phase 5a Wave 4 `ChiralityWallMaster.lean` — three-pillar synthesis

## Not covered

The sphaleron rate, the lattice result (it enters as a hypothesis), the gapped-interface conjecture, and
the size of CP violation, which is the other published reason against the standard scenario (Gavela et
al., hep-ph/9312215; Huet and Sather, hep-ph/9404302).
-/

noncomputable section

open Real

namespace SKEFTHawking.EWBaryogenesisChiralityWall

/-! ## 1. Sphaleron suppression structural form -/

/-- Sphaleron-rate Boltzmann suppression as a function of the broken-
phase VEV `v` and temperature `T`. Schematically the Klinkhamer-
Manton sphaleron rate per unit volume scales as
`Γ_sphal ~ (α_W T)⁴ exp(-E_sph/T)` with the sphaleron energy
`E_sph ~ 4π v / g_W`. We model the dimensionless suppression factor
`exp(-v/T)` as the load-bearing structural form: it goes to 0 fast
as `v/T → ∞` (broken phase, sphalerons frozen out) and to 1 as
`v/T → 0` (symmetric phase, sphalerons unsuppressed).

This is the *structural* form — the actual sphaleron rate carries
prefactors absorbed into the threshold. The decoupling condition
becomes `v/T > c` for `c ~ 1` (Cohen-Kaplan-Nelson). -/
def sphaleronSuppression (v T : ℝ) : ℝ :=
  Real.exp (- v / T)

/-- The sphaleron suppression factor is strictly positive at any
finite `v, T`. -/
theorem sphaleronSuppression_pos (v T : ℝ) :
    0 < sphaleronSuppression v T := by
  unfold sphaleronSuppression
  exact Real.exp_pos _

/-- The sphaleron suppression factor is at most 1 when `v/T ≥ 0`,
i.e., in the broken phase or the trivial unbroken phase. -/
theorem sphaleronSuppression_le_one (v T : ℝ) (h : 0 ≤ v / T) :
    sphaleronSuppression v T ≤ 1 := by
  unfold sphaleronSuppression
  have h_neg : -v / T ≤ 0 := by
    rw [neg_div]
    linarith
  calc Real.exp (-v / T)
      ≤ Real.exp 0 := Real.exp_le_exp.mpr h_neg
    _ = 1 := Real.exp_zero

/-- Sphaleron-decoupling predicate: the sphaleron rate is suppressed
enough for B-violation freeze-out iff `v/T > threshold`. The
conventional threshold is ~1 (Cohen-Kaplan-Nelson). -/
def SphaleronsDecoupled (v T threshold : ℝ) : Prop :=
  threshold < v / T

/-! ## 2. Chirality-wall obstruction predicate -/

/-- The ℤ₁₆ anomaly of the fermion content is not cancelled, so the discrete ℤ₄ symmetry cannot be
gauged with this content alone. A global ℤ₄ is not excluded. -/
def WallIntact (anomaly : ZMod 16) : Prop := anomaly ≠ 0

/-- The ℤ₁₆ anomaly of the fermion content cancels. This is a necessary condition for gauging ℤ₄. It
does not give a non-perturbative regulator of the chiral theory. -/
def WallCracked (anomaly : ZMod 16) : Prop := anomaly = 0

/-- Wall-intact and wall-cracked are mutually exclusive. -/
theorem wall_intact_xor_cracked (a : ZMod 16) :
    ¬ (WallIntact a ∧ WallCracked a) := by
  rintro ⟨h_int, h_cr⟩
  exact h_int h_cr

/-- Wall is either intact or cracked (decidable equality on
`ZMod 16`). The disjunction is the load-bearing exhaustivity
statement: every Z₁₆-classified fermion content falls in exactly
one chirality-wall regime. -/
theorem wall_intact_or_cracked (a : ZMod 16) :
    WallIntact a ∨ WallCracked a := by
  unfold WallIntact WallCracked
  exact (Decidable.em (a = 0)).symm

/-- **Substantive cross-bridge — SM-as-is wall is intact.** The
SM-no-ν_R has total fermion components 3 × 15 = 45 (per
`SMFermionData.total_components_without_nu_R`) and 45 mod 16 = 13
(per `Z16AnomalyComputation.three_gen_mod16`). Per
`Z16AnomalyComputation.three_gen_anomalous`, this is nonzero in
ZMod 16, hence the wall is intact for the SM-as-is. -/
theorem sm_no_nu_R_wall_intact :
    WallIntact (45 : ZMod 16) :=
  SKEFTHawking.three_gen_anomalous

/-- **Substantive cross-bridge to `Z16AnomalyComputation.three_gen_is_neg3`:**
the SM-no-ν_R Z₁₆ anomaly equals -3 (canonical sign-bearing form). The
proof composes the natural-representative identity `45 ≡ 13 (mod 16)`
with the upstream theorem that `(13 : ZMod 16) = -3`. The substantive
content is the *identification* of "3 generations × 15 components, no
ν_R" with the canonical -3 form used in Wang's classification. -/
theorem sm_no_nu_R_anomaly_eq_neg_three :
    (45 : ZMod 16) = -3 := by
  have h1 : (45 : ZMod 16) = (13 : ZMod 16) := by decide
  rw [h1]
  exact SKEFTHawking.three_gen_is_neg3

/-- **Substantive cross-bridge — single-generation SM with ν_R
wall cracks.** Consumes
`Z16AnomalyComputation.sm_anomaly_with_nu_R : (16 : ZMod 16) = 0`
to produce the wall-cracked statement at the single-generation
fermion count (16 components per generation). The substantive
content is the *identification* of the chirality-wall obstruction
with the Z₁₆-anomaly cancellation. -/
theorem sm_single_gen_with_nu_R_wall_cracks :
    WallCracked (16 : ZMod 16) :=
  SKEFTHawking.sm_anomaly_with_nu_R

/-- **Substantive multi-generation cross-bridge:** SM with three
right-handed neutrinos cracks the wall (3 × 16 = 48 components,
48 ≡ 0 mod 16). The proof body invokes
`Z16AnomalyComputation.sm_anomaly_with_nu_R` to discharge the
single-generation anomaly cancellation and combines via the
distributivity of multiplication over the ZMod 16 ring; this makes
the extension over generations explicit rather than collapsing to
a `decide`. -/
theorem sm_with_3nu_R_wall_cracks :
    WallCracked (48 : ZMod 16) := by
  unfold WallCracked
  have h1 : (48 : ZMod 16) = 3 * (16 : ZMod 16) := by decide
  rw [h1, SKEFTHawking.sm_anomaly_with_nu_R, mul_zero]

/-! ## 3. Compound predicates -/

/-- The conjunction of two independent conditions: (a) the ℤ₁₆ anomaly cancels, and (b) the transition
is first-order and strong enough (`EWPhaseTransition.IsBaryogenesisViable`). Only (b) is a condition
for baryogenesis. Condition (a) belongs to models that gauge the discrete ℤ₄ symmetry. -/
def EWBGViable (anomaly : ZMod 16)
    (p : SKEFTHawking.EWPhaseTransition.EWFiniteTParams)
    (threshold : ℝ) : Prop :=
  WallCracked anomaly ∧
  SKEFTHawking.EWPhaseTransition.IsBaryogenesisViable p threshold

/-! ## 4. Bridge theorems -/

/-- An uncancelled anomaly contradicts the first part of `EWBGViable`. This follows from the
definition. It is not a statement about sphalerons. -/
theorem ewbg_forbidden_if_wall_intact
    (anomaly : ZMod 16)
    (p : SKEFTHawking.EWPhaseTransition.EWFiniteTParams)
    (threshold : ℝ)
    (h_int : WallIntact anomaly) :
    ¬ EWBGViable anomaly p threshold := by
  rintro ⟨h_cr, _⟩
  exact h_int h_cr

/-- Without a cubic term the second part of `EWBGViable` fails, for every anomaly
(`EWPhaseTransition.crossover_excludes_baryogenesis`). -/
theorem ewbg_forbidden_if_transition_crossover
    (anomaly : ZMod 16)
    (p : SKEFTHawking.EWPhaseTransition.EWFiniteTParams)
    (threshold : ℝ)
    (h_co : SKEFTHawking.EWPhaseTransition.IsCrossoverEW p) :
    ¬ EWBGViable anomaly p threshold := by
  rintro ⟨_, h_via⟩
  exact SKEFTHawking.EWPhaseTransition.crossover_excludes_baryogenesis
    p threshold h_co h_via

/-- `EWBGViable` fails exactly when one of its two parts fails. -/
theorem ewbg_forbidden_iff_wall_intact_or_not_viable
    (anomaly : ZMod 16)
    (p : SKEFTHawking.EWPhaseTransition.EWFiniteTParams)
    (threshold : ℝ) :
    ¬ EWBGViable anomaly p threshold ↔
      (WallIntact anomaly ∨
       ¬ SKEFTHawking.EWPhaseTransition.IsBaryogenesisViable p threshold) := by
  unfold EWBGViable WallIntact WallCracked
  constructor
  · intro h
    by_cases h_a : anomaly = 0
    · right
      intro h_v
      exact h ⟨h_a, h_v⟩
    · left
      exact h_a
  · rintro (h_int | h_nv) ⟨h_cr, h_v⟩
    · exact h_int h_cr
    · exact h_nv h_v

/-! ## 5. SM benchmark — the punchline -/

/-- **The leading-order crossover condition.** It says that the cubic coefficient of the
leading-order potential `p` is zero. The Higgs mass does not occur in it, and it fails for the
Standard Model benchmark `EWPhaseTransition.smBenchmarkParams`, whose cubic coefficient is `0.029`
(`HypothesisAudit.klrs_fails_at_benchmark`).

The lattice result is a statement about the full theory. `H_LatticeEndpoint` states it, and
`sm_ewbg_forbidden_of_lattice_endpoint` draws the conclusion from it. -/
def H_KLRS_SM_Crossover
    (p : SKEFTHawking.EWPhaseTransition.EWFiniteTParams) : Prop :=
  SKEFTHawking.EWPhaseTransition.IsCrossoverEW p

/-- **Quantitative anchor:** SM m_H = 125.20 GeV exceeds the lattice
crossover endpoint m_H = 72.4 GeV by a factor greater than 1.5 —
explicit margin separating SM from the lattice transition boundary.
`sm_ewbg_forbidden_of_lattice_endpoint` uses the same two values.

**Provenance of both literals** (`src/core/provenance.py`,
`PARAMETER_PROVENANCE`), so that a revision to either published value
surfaces as provenance drift rather than as a silently-still-true
`norm_num`:

* `125.20` — `EW.M_H_GEV`, MEASURED, PDG 2024 (S. Navas et al.,
  Phys. Rev. D 110, 030001), DOI `10.1103/PhysRevD.110.030001`;
  code constant `EW_PARAMS['M_H_GEV']`.
* `72.4` — `EW.M_H_ENDPOINT_SM_GEV`, MEASURED, Csikor–Fodor–Heitger,
  Phys. Rev. Lett. 82, 21 (1999), DOI `10.1103/PhysRevLett.82.21`;
  code constant `EWBG_PARAMS['KLRS_M_H_CROSSOVER_THRESHOLD_GEV']`.
  ⚠️ ATTRIBUTION: 72.4 ± 1.7 GeV is **CFH 1999**, not KLRS 1996 — the
  KLRS 1996 abstract gives `70 GeV < m_{H,c} < 95 GeV`, most likely
  ~80 GeV, and contains no "72". The `KLRS_` prefix on the constant
  and on `H_KLRS_SM_Crossover` is historical naming only. -/
theorem sm_klrs_overshoot_ratio_gt_threshold :
    (1.5 : ℝ) < 125.20 / 72.4 := by norm_num

/-- Without right-handed neutrinos the first part of `EWBGViable` fails. -/
theorem sm_no_nu_R_ewbg_blocked
    (p : SKEFTHawking.EWPhaseTransition.EWFiniteTParams)
    (threshold : ℝ) :
    ¬ EWBGViable (45 : ZMod 16) p threshold :=
  ewbg_forbidden_if_wall_intact (45 : ZMod 16) p threshold
    sm_no_nu_R_wall_intact

/-- The SM + 3ν_R `EWBGViable` predicate reduces to the EW
phase-transition viability — the chirality-wall conjunct discharges
trivially via `sm_with_3nu_R_wall_cracks`. -/
theorem sm_with_3nu_R_ewbg_iff_first_order_strong
    (p : SKEFTHawking.EWPhaseTransition.EWFiniteTParams)
    (threshold : ℝ) :
    EWBGViable (48 : ZMod 16) p threshold ↔
      SKEFTHawking.EWPhaseTransition.IsBaryogenesisViable p threshold := by
  unfold EWBGViable
  refine ⟨And.right, fun h => ⟨sm_with_3nu_R_wall_cracks, h⟩⟩

/-- With three right-handed neutrinos the second part of `EWBGViable` fails if the potential has no
cubic term. `sm_ewbg_forbidden_of_lattice_endpoint` has the lattice result as its hypothesis. -/
theorem sm_with_3nu_R_ewbg_forbidden_under_klrs
    (p : SKEFTHawking.EWPhaseTransition.EWFiniteTParams)
    (threshold : ℝ)
    (h_klrs : H_KLRS_SM_Crossover p) :
    ¬ EWBGViable (48 : ZMod 16) p threshold :=
  ewbg_forbidden_if_transition_crossover (48 : ZMod 16) p threshold h_klrs

/-- Two statements about two fermion contents. With 45 components the first part of `EWBGViable` fails,
and with 48 the second part fails under `h_klrs`. It does not say that one content fails for two
reasons. -/
theorem sm_no_nu_R_ewbg_doubly_forbidden
    (p : SKEFTHawking.EWPhaseTransition.EWFiniteTParams)
    (threshold : ℝ)
    (h_klrs : H_KLRS_SM_Crossover p) :
    ¬ EWBGViable (45 : ZMod 16) p threshold ∧
    ¬ EWBGViable (48 : ZMod 16) p threshold :=
  ⟨sm_no_nu_R_ewbg_blocked p threshold,
   sm_with_3nu_R_ewbg_forbidden_under_klrs p threshold h_klrs⟩

/-! ## 6. The lattice endpoint -/

/-- **The lattice endpoint as a hypothesis about the full theory.** `strength m` is the jump
`v(T_c)/T_c` of the order parameter in the Standard Model with Higgs mass `m` in GeV. Above the
endpoint `72.4 GeV` (Csikor, Fodor and Heitger 1999) there is no first-order transition, so the jump
is zero. -/
def H_LatticeEndpoint (strength : ℝ → ℝ) : Prop := ∀ m, 72.4 < m → strength m = 0

/-- A jump that is present below the endpoint and absent above it satisfies the hypothesis. -/
theorem exists_latticeEndpoint : ∃ s : ℝ → ℝ, H_LatticeEndpoint s ∧ 0 < s 60 :=
  ⟨fun m => if 72.4 < m then 0 else 1, fun _ h => ite_eq_left h, by norm_num⟩

/-- A transition that is strong at the observed Higgs mass violates the hypothesis. -/
theorem not_latticeEndpoint {s : ℝ → ℝ} (h : 0 < s 125.20) : ¬ H_LatticeEndpoint s :=
  fun H => h.ne' (H _ (by norm_num))

/-- **Electroweak baryogenesis fails in the Standard Model at the observed Higgs mass.** The jump of the
order parameter does not exceed any nonnegative threshold. The anomaly does not occur in the statement. -/
theorem sm_ewbg_forbidden_of_lattice_endpoint {strength : ℝ → ℝ} (h : H_LatticeEndpoint strength)
    {threshold : ℝ} (ht : 0 ≤ threshold) : ¬ threshold < strength 125.20 := by
  rw [h _ (by norm_num)]
  exact not_lt.2 ht

end SKEFTHawking.EWBaryogenesisChiralityWall

end
