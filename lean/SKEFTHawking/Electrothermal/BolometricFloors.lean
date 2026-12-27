import SKEFTHawking.Electrothermal.ETFResponsivity
import SKEFTHawking.Detection.MatchedFilter

/-!
# Bolometric noise floors and the composed detector error floor (Phase 6EC, Wave 3)

The closing wave of the `6E*` detector-side stack. Wave 1 fixed the linearized electrothermal
model and its stability dichotomy; Wave 2 derived the responsivity and its `(1+ℒ)` correction.
This wave supplies the two noise channels a thermal detector actually has — **phonon**
(thermal-fluctuation) noise and the sensor's own **Johnson** noise referred to input power, with a
series load resistor's Johnson noise as an optional third — composes them in
quadrature through 6EB's algebra, and hands the result to 6EB's matched-filter budget and 6EA's
Gaussian threshold floor.

The capstone (`bolometer_error_floor`) is the statement the whole stack existed to make: *no
threshold readout of a thermal detector of this linearized class, through any admissible
single-shot filter, can average better than this error* — with every modelling assumption
(equilibrium, whiteness, uncorrelatedness, the device identification) sitting in the binder list.

**And its irreducible form** (`phonon_only_error_floor`, with the channel-agnostic
`phonon_floor_of_psd_ge` behind it) removes the Johnson channel from the *conclusion*: the floor
computed from the thermal-fluctuation channel alone still binds, so eliminating Johnson noise
entirely — or any other channel — cannot beat it. That is the phase's headline thesis, and until
2026-07-29 it was prose rather than a declaration: `bolometer_error_floor` bounds the error by
`Q(B(NEP_ph² + NEP_J²)/2)`, which is a statement about a detector that *has* Johnson noise. The
missing step was the budget's antitonicity in the noise PSD, now shipped in 6EB as
`Detection.matchedBudget_antitone_psd`.

## What is cited versus what is built

Per the roadmap, the FDT content is **cited, not re-derived**:

* The genuine FDT citation is `johnsonCurrentPSD_eq_johnsonNyquist`: the Johnson *current* PSD is
  `GrapheneNoiseFormula.johnsonNyquistPSD` at the **electrical** conductance `1/R` — right channel,
  right conductance, coherent units.
* The phonon prefactor `4·k_B·T²·G` is **asserted, not cited**: it is the thermal-fluctuation
  result, and it is *not* derivable from the Johnson–Nyquist declaration.
  `phonon_psd_eq_johnsonNyquist_scaled` records the arithmetic resemblance and nothing more — see
  its docstring, which states plainly that the identity holds for any `4·a·b²·c` and therefore
  constrains nothing.
* Quadrature composition is **6EB's** `nep_quadrature_two` / `nep_quadrature_add`, consumed with
  its `IsUncorrelatedAt` hypothesis intact. This wave does not restate quadrature.
* The error floor is **6EB's** `error_floor_from_budget` composed with **6EA's**
  `avgError_ge_gaussianQ_sharp`, reached through `matchedBudget` at `S₀ := NEP_total²`; the
  irreducible form additionally consumes 6EB's `matchedBudget_antitone_psd` and 6EA's
  `gaussianQ_antitone`, neither restated here.

## Conventions at the Wave-2 seam

Responsivities are **signed** (Wave 2, Guardrail 2); NEPs and PSDs are **magnitudes** (6EB:
`nepOfPSD S = √S ≥ 0`). Every referral in this file therefore divides by `|responsivityETF|`, and
as of 2026-07-29 Wave 2's own NEP transfers do too, so the two waves no longer disagree at the
seam. The magnitude is the right object for a noise density — but it carries **no** stability
information, which `loadJohnsonNEP_correction_magnitude_loses_stability_information` proves rather
than asserts (two bias points, identical `|1 − ℒ| = 4`, opposite sides of Wave 1's dichotomy).
Correcting a load budget is not certifying an operating point.

## Conventions (inherited, not re-chosen)

One-sided PSD throughout, from 6EB Wave 1's `IsWhiteFilteredVariance`. The phonon channel's
one-sided PSD is `4·k_B·T²·G` and the Johnson *current* PSD is `4·k_B·T/R`.

**Only the Johnson channels are referred through the responsivity.** Thermal-fluctuation noise
enters the heat balance at exactly the point the signal does, so it is already an input-referred
*power* and needs no responsivity step (`phononPSD`'s docstring); dividing it by the responsivity
would double-refer it. The asymmetry is physics, not an oversight.

**Where a Johnson source sits decides its transfer factor.** The sensor's own EMF is on the thermal
island and is suppressed exactly as the signal is, by `ownJohnsonTransfer = 1/(1+ℒ)`, so its
input-referred NEP equals the feedback-unaware one (`johnsonNEP_eq_naive`). A series load
resistor's EMF is off the island and carries `loadJohnsonTransfer = (1−ℒ)/(1+ℒ)`, so its
feedback-unaware budget is off by `|1 − ℒ|` (`loadJohnsonNEP_eq_abs_one_sub_loopGain_mul_naive`).
Both factors are derived from one circuit and heat-balance pair
(`solvesCoupledNoiseBalance_of_circuit`, `coupledNoiseBalance_current`). They agree with the
small-parasitic limits T. de Haan states below Eqs. (9) and (10) of arXiv:2509.01850, and with the
Irwin–Hilton NEPs quoted in M. De Lucia et al., arXiv:2411.01968, Eqs. (41)–(42), at `β = 0` and low
frequency. De Haan's loop gain, his Eq. (6), contains the series impedance and equals this file's
`ℒ` only when that impedance vanishes, so his finite-impedance expressions are not cited here.

Giving the sensor the load's factor misplaces the detector error floor: too high for `ℒ < 0` or
`ℒ > 2`, too low for `0 < ℒ < 2` (`loadTransfer_misassigned_floor_gt_iff`,
`loadTransfer_misassigned_floor_lt_iff`).

## Roadmap UNKNOWN-2, resolved as pre-decided

The white `4·k_B·T²·G` phonon form ships with the equilibrium hypothesis explicit
(`IsThermalFluctuationLimited`, a `Prop` parameter in the 6EB Wave-1 style). The `γ`-factor
gradient correction — for a detector with a non-negligible temperature drop across the link — is
now **modelled**: `phononPSDGamma` carries it, `IsThermalFluctuationLimitedGamma` is the
general-γ equilibrium hypothesis, and `phononPSD_eq_phononPSDGamma_one` pins the shipped form as
the `γ = 1` (isothermal-link) case.

**⚠ Direction corrected 2026-07-31.** This header previously recorded the `γ = 1` form as an
*optimistic* bound, on the strength of two theorems hypothesizing `γ > 1`. That is backwards.
Referred to the bolometer temperature, `γ ∈ (0, 1]` (Mather 1982 for the direction; the closed form
is the TES literature's F_link — see `phononPSDGamma`'s provenance note, and note that the folk
range [1/2, 1] does NOT bound it: `γ = 0.4731` at `r = 2, n = 4`), so the shipped form
**over**states the
phonon noise and the `γ = 1` floor **overstates the floor** for any gradient-loaded detector.
Note the direction carefully: this is **not** the fail-open under-counting that
`Control/CompositeReadoutCeilings.lean` names as its worst defect. It is the opposite failure — an
*over*stated floor, which yields false **refutations** (a detector that genuinely meets its spec is
declared impossible) rather than false passes. Both are overclaims; only this one is a floor stated
too high. It is now a theorem (`gammaOne_phononFloor_overstates`) rather than mis-recorded prose.

**⚠ Guardrail (inherited).** Every statement is about the *stated linearized model* with declared
noise hypotheses. No claim about any physical instrument.

**Publication target:** bundle **D12** — *Kernel-Verified Detector & Readout Metrology*.
-/

namespace SKEFTHawking.Electrothermal

open SKEFTHawking.Detection SKEFTHawking.QuantumNetwork MeasureTheory

namespace ETFModel

/-! ## The phonon (thermal-fluctuation) channel -/

/-- **One-sided phonon (thermal-fluctuation) noise PSD** of the thermal link: `4·k_B·T²·G`.

`kB` is Boltzmann's constant and `T` the operating temperature, in the dimensionless-reals unit
contract this series inherits from `GrapheneNoiseFormula`. This is the *power* PSD referred to the
absorber, so it composes directly against the matched-filter budget without a responsivity step —
which is why the phonon channel is the irreducible one. -/
noncomputable def phononPSD (m : ETFModel) (kB T : ℝ) : ℝ := 4 * kB * T ^ 2 * m.G

/-- **Phonon NEP** — the square root of `phononPSD`, via 6EB's `nepOfPSD` rather than a fresh
square root, so the spectral-NEP convention is the one 6EB fixed. -/
noncomputable def phononNEP (m : ETFModel) (kB T : ℝ) : ℝ := nepOfPSD (m.phononPSD kB T)

/-- **The equilibrium / white-approximation hypothesis, declared as a `Prop` parameter.**

`Vph` is the phonon channel's output-variance functional; the channel is thermal-fluctuation
limited exactly when that variance is white with one-sided PSD `phononPSD`. Carried as a
hypothesis for the same reason 6EB Wave 1 carries whiteness that way: the repo models no
stochastic processes, and both equilibrium and flatness are *modelling assumptions about the
link*, not consequences of the algebra. They appear in the binder list of every consuming
statement below. -/
def IsThermalFluctuationLimited (Vph : (ℝ → ℝ) → ℝ) (m : ETFModel) (kB T Tw : ℝ) : Prop :=
  IsWhiteFilteredVariance Vph (m.phononPSD kB T) Tw

/-- **An arithmetic resemblance, NOT a citation** — labelled as such deliberately.

    4·k_B·T²·G  =  johnsonNyquistPSD (k_B·T) G · T

This is true, and it constrains **nothing**: `johnsonNyquistPSD x y = 4·x·y`, so the identity holds
for *any* `4·a·b²·c` whatsoever. It is also unit-incoherent as a citation — `johnsonNyquistPSD`'s
declared contract is a **current** PSD at an **electrical** conductance, and `G` here is thermal.

It is kept only because the resemblance is worth recording, and it is named honestly so that no
reader mistakes it for provenance. The phonon prefactor is the **thermal-fluctuation** result and
is *asserted* by `phononPSD`; it is not derivable from Johnson–Nyquist. The genuine FDT citation in
this file is `johnsonCurrentPSD_eq_johnsonNyquist`.

*(Corrected 2026-07-29 after adversarial review, which showed the original "cited, not asserted"
docstring claim was false.)* -/
theorem phonon_psd_eq_johnsonNyquist_scaled (m : ETFModel) (kB T : ℝ) :
    m.phononPSD kB T = GrapheneNoiseFormula.johnsonNyquistPSD (kB * T) m.G * T := by
  unfold phononPSD GrapheneNoiseFormula.johnsonNyquistPSD
  ring

/-- The phonon PSD is positive at any physical bias point. -/
theorem phononPSD_pos (m : ETFModel) {kB T : ℝ} (hkB : 0 < kB) (hT : 0 < T) (hG : 0 < m.G) :
    0 < m.phononPSD kB T := by
  unfold phononPSD
  positivity

/-- **The spectral round trip:** `NEP_ph² = phononPSD`. Needs non-negativity of the PSD — this is
`nepOfPSD`'s square, not a definitional unfolding — and is what lets the declared equilibrium
hypothesis be handed to 6EB's quadrature machinery in `isWhite_of_thermalFluctuationLimited`. -/
theorem phononNEP_sq (m : ETFModel) {kB T : ℝ} (hnn : 0 ≤ m.phononPSD kB T) :
    m.phononNEP kB T ^ 2 = m.phononPSD kB T := by
  unfold phononNEP nepOfPSD
  exact Real.sq_sqrt hnn

/-- **The PSD-stated equilibrium hypothesis feeds 6EB's NEP²-stated quadrature algebra.**

`IsThermalFluctuationLimited` is stated with the *PSD*; `nep_quadrature_add` consumes whiteness
stated with the *squared NEP*. The bridge between them is `phononNEP_sq`, i.e. the spectral round
trip `(√S)² = S`, which is where the non-negativity hypothesis `hnn` is spent.

**Scope of the claim.** `IsThermalFluctuationLimited` is a *definitional alias* for
`IsWhiteFilteredVariance Vph (phononPSD …) Tw`, so it supplies a physically meaningful **name**,
not additional content — an abbreviation cannot make a consumer's hypothesis stronger or weaker.
What this lemma genuinely contributes is the `√`-round-trip conversion, and what the consumers
genuinely contribute is discharging `hnn` from the *physical* hypotheses `0 < kB`, `0 < T`,
`0 < G` through `phononPSD_pos` rather than carrying an abstract non-negativity binder.
*(Claim narrowed 2026-07-29 after adversarial review: the earlier docstring credited the alias
with the work.)* -/
theorem isWhite_of_thermalFluctuationLimited {Vph : (ℝ → ℝ) → ℝ} {m : ETFModel} {kB T Tw : ℝ}
    (hlim : IsThermalFluctuationLimited Vph m kB T Tw) (hnn : 0 ≤ m.phononPSD kB T) :
    IsWhiteFilteredVariance Vph (m.phononNEP kB T ^ 2) Tw := by
  rw [m.phononNEP_sq hnn]
  exact hlim

/-- **The phonon floor is monotone in the thermal conductance** — a better-isolated detector is
quieter, and strictly so. A screen, not a platitude: it makes the shipped form falsifiable against
a reported NEP that improves with increasing `G`. -/
theorem phononPSD_strictMono_conductance {m m' : ETFModel} {kB T : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hG : m.G < m'.G) :
    m.phononPSD kB T < m'.phononPSD kB T := by
  unfold phononPSD
  have h4 : 0 < 4 * kB * T ^ 2 := by positivity
  exact mul_lt_mul_of_pos_left hG h4

/-- **The general (γ-corrected) thermal-fluctuation PSD**, `4·γ·k_B·T²·G`.

`γ` is the thermal-link gradient factor — F_link in the TES instrument literature. Referred to
the **bolometer** temperature `T` and the conductance `G(T)` at that temperature (the convention
`phononPSD` fixes), it obeys `0 < γ ≤ 1`: `γ = 1` exactly in the isothermal-link limit (bolometer
temperature → bath temperature), decreasing under load toward the asymptote `n/(2n+1)` — which is
`4/9 = 0.444` at `n = 4`, **not** `1/2`.

**Provenance (added 2026-07-31; previously the prefactor was asserted).** Mather's non-equilibrium
bolometer theory [Appl. Opt. **21**, 1125 (1982), DOI 10.1364/AO.21.001125] establishes that phonon
noise in the link is *reduced* relative to the equilibrium `4k_BT²G` form — by as much as 30 %. In
the diffuse phonon-conduction case the factor is

    γ  =  n/(2n+1) · ((T_b/T_s)^(2n+1) − 1)/((T_b/T_s)^n − 1) · (T_b/T_s)^(−(n+1))

with `n` the thermal-conductivity index and `T_b/T_s` the bolometer-to-bath temperature ratio
(the third factor admits two equivalent readings — the change of variable `t = 1/r`,
and the re-referencing of `G` via `G ∝ T^(n−1)`; they agree since `r^−(n−1) · r^−2 = r^−(n+1)`). It tends to `1` as `T_b/T_s → 1`, equals
`0.4731` at `T_b/T_s = 2, n = 4`, and decreases to `n/(2n+1)` as `T_b/T_s → ∞`.

⚠️ **Two corrections, 2026-07-31 (D12 Stage-13 rounds 3-4).** (i) The asymptote is `n/(2n+1)`
(`4/9 = 0.444` at `n = 4`), **not** `1/2`, and `0.4731` already sits below `1/2` — so the folk
range `F_link ∈ [1/2, 1]` does not bound this expression and must not be cited as corroborating it.
(ii) `γ` multiplies the **PSD**, so `0.4731` is a `53 %` PSD reduction, equivalently `31 %` in
amplitude. Mather's "as much as 30 %" is quoted with no stated convention, and the two readings
differ by 21.5 points (52.7 % vs 31.2 % at `γ(2,4) = 0.47315`; 52.7 − 31.2; the rounded figures give 22), so the comparison needs one fixed. Read as a *maximum* the amplitude reading is
the closer fit (max amplitude reduction `33 %` at `n = 4`, against a max PSD reduction of `56 %`) —
but no stronger claim is supportable: the closed form attains **every** PSD reduction in
`[0, 56 %)`, including `30 %` at `r ≈ 1.19`, so no argument from the available range settles it, and
this project holds Mather in abstract only.

Two earlier notes here were wrong in opposite directions — the first compared across conventions and
concluded Mather did not cover these values; the second asserted the amplitude reading as settled
fact. -/
noncomputable def phononPSDGamma (m : ETFModel) (kB T γ : ℝ) : ℝ := 4 * γ * kB * T ^ 2 * m.G

/-- **The shipped phonon PSD is exactly the `γ = 1` case** — the isothermal-link limit. -/
theorem phononPSD_eq_phononPSDGamma_one (m : ETFModel) (kB T : ℝ) :
    m.phononPSD kB T = m.phononPSDGamma kB T 1 := by
  unfold phononPSD phononPSDGamma
  ring

/-- **γ can only REDUCE the phonon PSD**: for `0 < γ < 1` the true PSD is *strictly below* the
shipped `γ = 1` form.

⚠️ **Direction corrected 2026-07-31 (physics error, not a wording change).** Two now-deleted
theorems — a gamma-correction-not-modelled statement and a phononPSD-below-phononPSDGamma
statement — hypothesized `1 < γ` and concluded the shipped form was an *optimistic* bound. (Their
names are deliberately not backticked here: they no longer resolve.) That is backwards: `γ` is
bounded above by `1` (see `phononPSDGamma`'s provenance note), so `1 < γ` is an unphysical regime
and the shipped form is an **over**estimate of the phonon noise, never an underestimate. The
consequence for this module's stated defect class is the opposite of what was recorded — see
`gammaOne_phononFloor_overstates`. -/
theorem phononPSDGamma_lt_phononPSD (m : ETFModel) {kB T γ : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hG : 0 < m.G) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    m.phononPSDGamma kB T γ < m.phononPSD kB T := by
  have hpos := m.phononPSD_pos hkB hT hG
  unfold phononPSDGamma
  unfold phononPSD at hpos ⊢
  nlinarith

/-- The non-strict form, valid on the whole physical range `γ ≤ 1`. -/
theorem phononPSDGamma_le_phononPSD (m : ETFModel) {kB T γ : ℝ}
    (hkB : 0 ≤ kB) (hG : 0 ≤ m.G) (hγ : γ ≤ 1) :
    m.phononPSDGamma kB T γ ≤ m.phononPSD kB T := by
  unfold phononPSDGamma phononPSD
  nlinarith [mul_nonneg (mul_nonneg hkB (sq_nonneg T)) hG]

/-- **The `γ = 1` floor is NOT conservative for a gradient-loaded detector — it OVERSTATES.**

This is the scope statement that matters, and it points the opposite way from the one this module
shipped until 2026-07-31. A floor claims `error ≥ F`. Because the true `γ` is `< 1` for any
detector with a real temperature gradient across its link, the true phonon PSD — and hence the
true noise floor — is *strictly below* the one computed at `γ = 1`. A detector can therefore sit
strictly between the true floor and the shipped floor, so asserting the `γ = 1` floor of this
module for such a detector is an **overclaim** — specifically a floor stated too *high*, whose
consequence is a false **refutation** (a conforming detector declared impossible). This is the
mirror image of the fail-open under-counting defect that
`Control/CompositeReadoutCeilings.lean`'s header is gated on, not an instance of it.

The shipped theorems are not unsound: every one of them is conditional on
`IsThermalFluctuationLimited`, which pins the variance to be white *at the `γ = 1` PSD*, so a
gradient-loaded detector simply fails their hypothesis and they say nothing about it. What was
wrong was the recorded *direction of the risk*. Consumers wanting the general case should carry
`IsThermalFluctuationLimitedGamma` below. -/
theorem gammaOne_phononPSD_overstates (m : ETFModel) {kB T γ : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hG : 0 < m.G) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    m.phononPSDGamma kB T γ < m.phononPSD kB T ∧ m.phononPSD kB T = m.phononPSDGamma kB T 1 :=
  ⟨m.phononPSDGamma_lt_phononPSD hkB hT hG hγ0 hγ1, m.phononPSD_eq_phononPSDGamma_one kB T⟩

/-- **The γ-corrected matched budget is at least the `γ = 1` one.** Lower noise PSD ⇒ larger
budget. This is the first link of the PSD → floor chain; it is `matchedBudget_antitone_psd`
instantiated at the two phonon PSDs. -/
theorem matchedBudget_gamma_ge (m : ETFModel) {kB T γ Tw : ℝ} (s : ℝ → ℝ)
    (hkB : 0 < kB) (hT : 0 < T) (hG : 0 < m.G) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    matchedBudget (m.phononPSD kB T) Tw s ≤ matchedBudget (m.phononPSDGamma kB T γ) Tw s := by
  refine matchedBudget_antitone_psd ?_ ?_ s
  · unfold phononPSDGamma; positivity
  · exact m.phononPSDGamma_le_phononPSD hkB.le hG.le hγ1

/-- **THE FLOOR ITSELF OVERSTATES, not merely the PSD.**

For a gradient-loaded link (`γ < 1`) the Gaussian separation floor computed at the *true* PSD is
**≤** the one computed at the shipped `γ = 1` PSD:

    gaussianQ (matchedBudget (phononPSDGamma … γ) Tw s / 2)
      ≤ gaussianQ (matchedBudget (phononPSD …)       Tw s / 2)

so asserting the `γ = 1` floor for such a detector is an overclaim — a floor stated too **high**,
whose consequence is a false **refutation** (a conforming detector declared impossible). That is the
mirror image of the fail-open under-counting defect `Control/CompositeReadoutCeilings.lean`'s header
is gated on, not an instance of it.

⚠️ **Why this theorem exists (D12 Stage-13 round-3 BLOCKER 3.1).** The paper cited
`gammaOne_phononPSD_overstates` (then named `…_phononFloor_overstates`) for exactly this floor
claim, but that statement compares *PSDs* and adds a definitional identity — it says nothing about a
floor, and its two conjuncts were the two other theorems the same sentence already cited. The
PSD → floor step was real but unproved. It is proved here: lower PSD ⇒ larger matched budget
(`matchedBudget_gamma_ge`) ⇒ smaller Gaussian tail (`gaussianQ_antitone`). The misnamed theorem was
renamed to what it actually states. -/
theorem gammaOne_phononFloor_overstates (m : ETFModel) {kB T γ Tw : ℝ} (s : ℝ → ℝ)
    (hkB : 0 < kB) (hT : 0 < T) (hG : 0 < m.G) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    gaussianQ (matchedBudget (m.phononPSDGamma kB T γ) Tw s / 2)
      ≤ gaussianQ (matchedBudget (m.phononPSD kB T) Tw s / 2) := by
  refine gaussianQ_antitone ?_
  have h := m.matchedBudget_gamma_ge (kB := kB) (T := T) (γ := γ) (Tw := Tw) s hkB hT hG hγ0 hγ1
  linarith

/-- **The floor overstates STRICTLY**, given a genuinely gradient-loaded link (`γ < 1`) and a
signal-carrying template (`0 < ∫₀^Tw s²`).

`gammaOne_phononFloor_overstates` gives only `≤`, which establishes non-*under*statement. The claim
that a `γ = 1` floor \"overstates\" — i.e. that a conforming detector can sit **strictly** between
the true floor and the shipped one, producing a false refutation — needs this strict form
(D12 Stage-13 round-4 finding). Both extra hypotheses are load-bearing: at `γ = 1` the two floors
coincide, and at zero template energy both matched budgets collapse to `√0 = 0` and the floors
coincide again. -/
theorem gammaOne_phononFloor_overstates_strict (m : ETFModel) {kB T γ Tw : ℝ} (s : ℝ → ℝ)
    (hkB : 0 < kB) (hT : 0 < T) (hG : 0 < m.G) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hE : 0 < ∫ x in (0:ℝ)..Tw, s x ^ 2) :
    gaussianQ (matchedBudget (m.phononPSDGamma kB T γ) Tw s / 2)
      < gaussianQ (matchedBudget (m.phononPSD kB T) Tw s / 2) := by
  have hSγ : 0 < m.phononPSDGamma kB T γ := by unfold phononPSDGamma; positivity
  have hS1 : 0 < m.phononPSD kB T := m.phononPSD_pos hkB hT hG
  have hlt : m.phononPSDGamma kB T γ < m.phononPSD kB T :=
    m.phononPSDGamma_lt_phononPSD hkB hT hG hγ0 hγ1
  have hbudget : matchedBudget (m.phononPSD kB T) Tw s
      < matchedBudget (m.phononPSDGamma kB T γ) Tw s := by
    unfold matchedBudget
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    gcongr
  refine gaussianQ_strictAnti ?_
  linarith

/-- **The general-γ equilibrium hypothesis**, so a consumer modelling a gradient-loaded link has a
declared `Prop` to carry instead of being silently restricted to `γ = 1`. The `γ = 1` instance is
definitionally `IsThermalFluctuationLimited`, recorded by
`isThermalFluctuationLimitedGamma_one_iff`. -/
def IsThermalFluctuationLimitedGamma (Vph : (ℝ → ℝ) → ℝ) (m : ETFModel) (kB T γ Tw : ℝ) : Prop :=
  IsWhiteFilteredVariance Vph (m.phononPSDGamma kB T γ) Tw

/-- The general-γ hypothesis at `γ = 1` is the shipped one. -/
theorem isThermalFluctuationLimitedGamma_one_iff {Vph : (ℝ → ℝ) → ℝ} {m : ETFModel} {kB T Tw : ℝ} :
    IsThermalFluctuationLimitedGamma Vph m kB T 1 Tw ↔ IsThermalFluctuationLimited Vph m kB T Tw := by
  unfold IsThermalFluctuationLimitedGamma IsThermalFluctuationLimited
  rw [m.phononPSD_eq_phononPSDGamma_one kB T]

/-! ## The Johnson channels, referred to input power

Two resistors generate Johnson noise in a voltage-biased bolometer circuit: the sensor itself, on
the thermal island, and whatever sits in series with it off the island (a load, shunt or parasitic
resistance). Their EMFs enter the current loop identically. They enter the **heat balance**
differently, and that is what separates their transfer factors:

* the power delivered to the island is `I · V_island`, and the sensor's own EMF is inside the
  island, so `V_island = I·R − v_own` and the EMF contributes `−I₀·v_own` directly;
* an off-island EMF contributes no direct term; it acts only through the current it drives.

`SolvesCoupledNoiseBalance` is the linearized pair, `solvesCoupledNoiseBalance_of_circuit` derives
it from the nonlinear loop and heat-balance equations, and both transfer factors are read off its
solution. -/

/-- **One-sided Johnson current-noise PSD** of the bias-point resistance: `4·k_B·T/R`. Stated in
the same convention as `phononPSD` (both are `johnsonNyquistPSD`-shaped; here the conductance is
the electrical `1/R`). -/
noncomputable def johnsonCurrentPSD (m : ETFModel) (kB T : ℝ) : ℝ := 4 * kB * T / m.R

/-- **The linearized low-frequency circuit and heat-balance pair**, with a series resistance `R_L`
off the thermal island, an absorbed signal power `pSig`, the sensor's own Johnson EMF `vOwn` and
the series resistor's EMF `vLoad`:

    (R + R_L)·δI + I₀·(dR/dT)·δT = vOwn + vLoad
    G·δT = pSig + 2·V·δI + I₀²·(dR/dT)·δT − I₀·vOwn          (I₀ = V/R)

`V` is the bias voltage across the sensor. The sensor's resistance depends on temperature only
(`β = 0`), as everywhere in this model. `solvesCoupledNoiseBalance_of_circuit` derives the pair. -/
structure SolvesCoupledNoiseBalance (m : ETFModel) (R_L pSig vOwn vLoad δI δT : ℝ) : Prop where
  loop : (m.R + R_L) * δI + m.V / m.R * m.dRdT * δT = vOwn + vLoad
  heat : m.G * δT
    = pSig + 2 * m.V * δI + (m.V / m.R) ^ 2 * m.dRdT * δT - m.V / m.R * vOwn

/-- **The linearized pair is the first-order part of the nonlinear circuit.**

`cur` and `temp` are the current and temperature as functions of a perturbation strength `ε`.
Near `ε = 0` they satisfy Kirchhoff's voltage law and the steady heat balance,

    I·(R(T) + R_L) = V_b + ε·vOwn + ε·vLoad
    P_bath(T)      = P₀ + ε·pSig + I·(I·R(T) − ε·vOwn),

where `I·R(T) − ε·vOwn` is the voltage across the island. Differentiating both at `ε = 0` gives
`SolvesCoupledNoiseBalance`. The `−I₀·vOwn` heating term, which distinguishes the sensor's own
noise from a load resistor's, comes out of the derivative of `I · V_island`. -/
theorem solvesCoupledNoiseBalance_of_circuit (m : ETFModel) (hR : m.R ≠ 0)
    {Rf Pbath cur temp : ℝ → ℝ} {T₀ R_L Vb P₀ pSig vOwn vLoad δI δT : ℝ}
    (hRf : HasDerivAt Rf m.dRdT T₀) (hRf₀ : Rf T₀ = m.R) (hPb : HasDerivAt Pbath m.G T₀)
    (hI : HasDerivAt cur δI 0) (hI₀ : cur 0 = m.V / m.R)
    (hθ : HasDerivAt temp δT 0) (hθ₀ : temp 0 = T₀)
    (hloop : ∀ᶠ ε in nhds (0 : ℝ),
      cur ε * (Rf (temp ε) + R_L) = Vb + ε * vOwn + ε * vLoad)
    (hheat : ∀ᶠ ε in nhds (0 : ℝ),
      Pbath (temp ε) = P₀ + ε * pSig + cur ε * (cur ε * Rf (temp ε) - ε * vOwn)) :
    m.SolvesCoupledNoiseBalance R_L pSig vOwn vLoad δI δT := by
  subst hθ₀
  have hRθ : HasDerivAt (fun ε => Rf (temp ε)) (m.dRdT * δT) 0 := hRf.comp 0 hθ
  have hPθ : HasDerivAt (fun ε => Pbath (temp ε)) (m.G * δT) 0 := hPb.comp 0 hθ
  have hlin : ∀ c : ℝ, HasDerivAt (fun ε : ℝ => ε * c) c 0 := fun c => by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const c
  constructor
  · have hl := hI.fun_mul (hRθ.add_const R_L)
    have hr := ((hlin vOwn).const_add Vb).fun_add (hlin vLoad)
    have h := hl.unique (hr.congr_of_eventuallyEq hloop)
    rw [hI₀, hRf₀] at h
    linear_combination h
  · have hr := ((hlin pSig).const_add P₀).fun_add
      (hI.fun_mul ((hI.fun_mul hRθ).fun_sub (hlin vOwn)))
    have h := hPθ.unique (hr.congr_of_eventuallyEq hheat)
    rw [hI₀, hRf₀] at h
    have hV : m.V / m.R * m.R = m.V := div_mul_cancel₀ _ hR
    linear_combination h + 2 * δI * hV

/-- **The current response to every source at once, for any series resistance.**

    δI · ( R·(1+ℒ) + R_L·(1−ℒ) ) = vOwn + (1−ℒ)·vLoad − (V·(dR/dT)/(R·G))·pSig

All three transfer factors below are the `R_L = 0` readings of this identity. -/
theorem coupledNoiseBalance_current (m : ETFModel) (hR : m.R ≠ 0) (hG : m.G ≠ 0)
    {R_L pSig vOwn vLoad δI δT : ℝ}
    (h : m.SolvesCoupledNoiseBalance R_L pSig vOwn vLoad δI δT) :
    δI * (m.R * (1 + m.loopGain) + R_L * (1 - m.loopGain))
      = vOwn + (1 - m.loopGain) * vLoad - m.V * m.dRdT / (m.R * m.G) * pSig := by
  have hℒ : m.loopGain = (m.V / m.R) ^ 2 * m.dRdT / m.G := by
    unfold loopGain; field_simp
  have hs : m.V * m.dRdT / (m.R * m.G) = m.V / m.R * m.dRdT / m.G := by field_simp
  have hV : m.V = m.V / m.R * m.R := (div_mul_cancel₀ _ hR).symm
  obtain ⟨hloop, hheat⟩ := h
  rw [hℒ, hs]
  generalize m.V / m.R = i at *
  rw [hV] at hheat
  field_simp
  linear_combination (m.G - i ^ 2 * m.dRdT) * hloop - i * m.dRdT * hheat

/-- **Input-referring removes the series resistance.** If a signal power `pSig` and a pair of EMFs
`(vOwn, vLoad)` drive the same current through the same circuit, then

    (V·(dR/dT)/(R·G)) · pSig = −( vOwn + (1−ℒ)·vLoad )

for **every** `R_L`. A series resistance rescales the signal and the noise currents by the same
denominator, so the input-referred NEPs below, although written with the stiff-bias (`R_L = 0`)
responsivity, hold at any `R_L` with `R·(1+ℒ) + R_L·(1−ℒ) ≠ 0`, provided `ℒ ≠ 0` and `1 + ℒ ≠ 0`.
The last condition is a limit of the *definitions*, not of the circuit: at `ℒ = −1` they divide by
zero and return `0`, an optimistic junk value, although a circuit with `R_L ≠ 0` still responds. -/
theorem coupledNoiseBalance_inputReferred (m : ETFModel) (hR : m.R ≠ 0) (hG : m.G ≠ 0)
    {R_L pSig vOwn vLoad δI δT δT' : ℝ}
    (hsig : m.SolvesCoupledNoiseBalance R_L pSig 0 0 δI δT)
    (hnoise : m.SolvesCoupledNoiseBalance R_L 0 vOwn vLoad δI δT') :
    m.V * m.dRdT / (m.R * m.G) * pSig = -(vOwn + (1 - m.loopGain) * vLoad) := by
  have h₁ := m.coupledNoiseBalance_current hR hG hsig
  have h₂ := m.coupledNoiseBalance_current hR hG hnoise
  linear_combination h₁ - h₂

/-- **Transfer factor of the sensor's own Johnson noise**, `1/(1 + ℒ)`.

The sensor's EMF does work on the island as well as driving current. The two heating terms
`2·V·δI` and `−I₀·vOwn` leave exactly the suppression electrothermal feedback applies to a signal
(`ownJohnson_transfer_eq`). At `ℒ = 0` the factor is `1`; at strong feedback it vanishes. -/
noncomputable def ownJohnsonTransfer (m : ETFModel) : ℝ := 1 / (1 + m.loopGain)

/-- **Transfer factor of a series load resistor's Johnson noise**, `(1 − ℒ)/(1 + ℒ)`.

The load's EMF is off the thermal island, so it heats the sensor only through the current it
drives (`loadJohnson_transfer_eq`). The factor vanishes at `ℒ = 1` and tends to `−1` at strong
feedback: electrothermal feedback does **not** suppress noise from outside the island. -/
noncomputable def loadJohnsonTransfer (m : ETFModel) : ℝ :=
  (1 - m.loopGain) / (1 + m.loopGain)

/-- **The own-noise transfer factor, derived.** Under stiff voltage bias (`R_L = 0`) the current
driven by the sensor's own EMF is `(1/R)·1/(1+ℒ)` per volt. -/
theorem ownJohnson_transfer_eq (m : ETFModel) (hR : m.R ≠ 0) (hG : m.G ≠ 0)
    (hL : 1 + m.loopGain ≠ 0) {v δI δT : ℝ}
    (h : m.SolvesCoupledNoiseBalance 0 0 v 0 δI δT) :
    δI = m.ownJohnsonTransfer / m.R * v := by
  have h' := m.coupledNoiseBalance_current hR hG h
  unfold ownJohnsonTransfer
  field_simp
  linear_combination h'

/-- **The load-noise transfer factor, derived.** In the limit of a small series resistance
(`R_L = 0` in the loop) the current driven by the load's EMF is `(1/R)·(1−ℒ)/(1+ℒ)` per volt. -/
theorem loadJohnson_transfer_eq (m : ETFModel) (hR : m.R ≠ 0) (hG : m.G ≠ 0)
    (hL : 1 + m.loopGain ≠ 0) {v δI δT : ℝ}
    (h : m.SolvesCoupledNoiseBalance 0 0 0 v δI δT) :
    δI = m.loadJohnsonTransfer / m.R * v := by
  have h' := m.coupledNoiseBalance_current hR hG h
  unfold loadJohnsonTransfer
  field_simp
  linear_combination h'

/-- **The same pair returns the ETF responsivity for a signal**, so the noise and the signal are
referred through one circuit model rather than two. -/
theorem coupledNoiseBalance_signal_eq_responsivityETF (m : ETFModel) (hR : m.R ≠ 0)
    (hG : m.G ≠ 0) (hL : 1 + m.loopGain ≠ 0) {p δI δT : ℝ}
    (h : m.SolvesCoupledNoiseBalance 0 p 0 0 δI δT) :
    δI = m.responsivityETF * p := by
  have h' := m.coupledNoiseBalance_current hR hG h
  have h'' : δI * (m.R * (1 + m.loopGain)) = -(m.V * m.dRdT / (m.R * m.G) * p) := by
    linear_combination h'
  rw [eq_div_of_mul_eq (mul_ne_zero hR hL) h'']
  unfold responsivityETF currentTempSlope effectiveConductance
  field_simp

/-- **The coupled pair is solvable for any sources and any series resistance** with
`R·(1+ℒ) + R_L·(1−ℒ) ≠ 0`, so the transfer theorems above are not vacuous. -/
theorem exists_solvesCoupledNoiseBalance (m : ETFModel) (hR : m.R ≠ 0) (hG : m.G ≠ 0)
    {R_L : ℝ} (hD : m.R * (1 + m.loopGain) + R_L * (1 - m.loopGain) ≠ 0)
    (pSig vOwn vLoad : ℝ) :
    ∃ δI δT, m.SolvesCoupledNoiseBalance R_L pSig vOwn vLoad δI δT := by
  have hV : 2 * m.V = 2 * (m.V / m.R * m.R) := by rw [div_mul_cancel₀ _ hR]
  have hℒ : m.G * m.loopGain = (m.V / m.R) ^ 2 * m.dRdT := by
    unfold loopGain; field_simp
  -- the determinant of the pair is `G` times the denominator of the current response
  have hdet : (m.R + R_L) * (m.G - (m.V / m.R) ^ 2 * m.dRdT)
      + 2 * m.V * (m.V / m.R * m.dRdT) ≠ 0 := by
    have : (m.R + R_L) * (m.G - (m.V / m.R) ^ 2 * m.dRdT) + 2 * m.V * (m.V / m.R * m.dRdT)
        = m.G * (m.R * (1 + m.loopGain) + R_L * (1 - m.loopGain)) := by
      rw [hV]; linear_combination (R_L - m.R) * hℒ
    rw [this]; exact mul_ne_zero hG hD
  set det := (m.R + R_L) * (m.G - (m.V / m.R) ^ 2 * m.dRdT)
    + 2 * m.V * (m.V / m.R * m.dRdT) with hdef
  refine ⟨((m.G - (m.V / m.R) ^ 2 * m.dRdT) * (vOwn + vLoad)
      - m.V / m.R * m.dRdT * (pSig - m.V / m.R * vOwn)) / det,
    ((m.R + R_L) * (pSig - m.V / m.R * vOwn) + 2 * m.V * (vOwn + vLoad)) / det, ?_, ?_⟩
  · generalize m.V / m.R = i at *
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet, hdef]
    ring
  · generalize m.V / m.R = i at *
    rw [← sub_eq_zero]
    have : ∀ a b : ℝ, m.G * (b / det) - (pSig + 2 * m.V * (a / det)
        + i ^ 2 * m.dRdT * (b / det) - i * vOwn)
        = ((m.G - i ^ 2 * m.dRdT) * b - 2 * m.V * a - (pSig - i * vOwn) * det) / det := by
      intro a b; field_simp; ring
    rw [this, div_eq_zero_iff]
    left; rw [hdef]; ring

/-- **Johnson NEP of the sensor's own resistance, referred to input power.**

    NEP_J = √(4·k_B·T/R) · |1/(1+ℒ)| / |R_etf|

Electrothermal feedback suppresses the sensor's own Johnson current and the signal current by the
same factor `1 + ℒ`, so the input-referred value is the one a feedback-unaware budget computes
(`johnsonNEP_eq_naive`), and `NEP_J² = 4·k_B·T·P_J/ℒ²` with `P_J = V²/R` (`johnsonNEP_sq_eq`).

**Scope.** Low frequency, `β = 0`. A current-dependent resistance multiplies the source PSD by a
non-equilibrium factor (`1 + 2β` to first order) that this model does not carry. -/
noncomputable def johnsonNEP (m : ETFModel) (kB T : ℝ) : ℝ :=
  nepOfPSD (m.johnsonCurrentPSD kB T) * |m.ownJohnsonTransfer| / |m.responsivityETF|

/-- **Current PSD of a series load resistor's Johnson noise at stiff bias, before feedback**:
the load's EMF PSD `4·k_B·T_L·R_L` over `R²`. The load has its own resistance and temperature. -/
noncomputable def loadJohnsonCurrentPSD (m : ETFModel) (kB T_L R_L : ℝ) : ℝ :=
  4 * kB * T_L * R_L / m.R ^ 2

/-- **Johnson NEP of a series load resistor, referred to input power.**

    NEP_L = √(4·k_B·T_L·R_L/R²) · |(1−ℒ)/(1+ℒ)| / |R_etf|

By `coupledNoiseBalance_inputReferred` this is not restricted to `R_L ≪ R`: the series resistance
cancels between signal and noise, under the conditions stated there. The physical range is
`0 ≤ R_L`, `0 ≤ T_L`; a negative product `T_L·R_L` makes the PSD negative and `√` returns `0`. -/
noncomputable def loadJohnsonNEP (m : ETFModel) (kB T_L R_L : ℝ) : ℝ :=
  nepOfPSD (m.loadJohnsonCurrentPSD kB T_L R_L) * |m.loadJohnsonTransfer| / |m.responsivityETF|

/-- **The Johnson current PSD is the repo-canonical Johnson–Nyquist declaration**, at the
*electrical* conductance `1/R` — a genuine citation with matching units, unlike a rearrangement
that would hold for any product. -/
theorem johnsonCurrentPSD_eq_johnsonNyquist (m : ETFModel) (kB T : ℝ) (hR : m.R ≠ 0) :
    m.johnsonCurrentPSD kB T = GrapheneNoiseFormula.johnsonNyquistPSD (kB * T) (1 / m.R) := by
  unfold johnsonCurrentPSD GrapheneNoiseFormula.johnsonNyquistPSD
  field_simp

/-- **The Johnson current PSD is positive at any physical bias point** — the counterpart of
`phononPSD_pos`, and the fact every consumer of the Johnson channel actually needs. Shipped as a
matched pair with the degenerate-branch disclosure below so the two branches are visible together
rather than only the flattering one. -/
theorem johnsonCurrentPSD_pos (m : ETFModel) {kB T : ℝ} (hkB : 0 < kB) (hT : 0 < T)
    (hR : 0 < m.R) : 0 < m.johnsonCurrentPSD kB T := by
  unfold johnsonCurrentPSD
  positivity

/-- **The `R = 0` branch is junk, and it is junk in the OPTIMISTIC direction** — disclosed, because
an undisclosed optimistic branch is the dangerous kind.

At `R = 0` Lean's total division makes `johnsonCurrentPSD = 4·k_B·T/0 = 0`: a **noise-free**
Johnson channel. Physically there is no resistive bias point at `R = 0` (the voltage-biased Joule
power `V²/R` is undefined there, exactly as Wave 1's `loopGain_R_hypothesis_load_bearing`
records), so the `0` is an artefact — but unlike a junk value that merely blocks a conclusion,
this one *manufactures* a favourable one: `phononLimited_R_hypothesis_load_bearing` shows the
resulting model is certified phonon-limited by this file's own screen.

Every statement that reads physics into the Johnson channel must therefore carry `0 < R`. -/
theorem johnsonCurrentPSD_of_R_eq_zero (m : ETFModel) (kB T : ℝ) (hR : m.R = 0) :
    m.johnsonCurrentPSD kB T = 0 := by
  unfold johnsonCurrentPSD
  rw [hR, div_zero]

/-- **The naive Johnson budget** — bare responsivity, and no electrothermal transfer on the noise
source. This is what a budget written without ETF awareness computes. -/
noncomputable def johnsonNEPNaive (m : ETFModel) (kB T : ℝ) : ℝ :=
  nepOfPSD (m.johnsonCurrentPSD kB T) / |m.responsivityBare|

/-- **The naive load-resistor budget** — bare responsivity, no electrothermal transfer. -/
noncomputable def loadJohnsonNEPNaive (m : ETFModel) (kB T_L R_L : ℝ) : ℝ :=
  nepOfPSD (m.loadJohnsonCurrentPSD kB T_L R_L) / |m.responsivityBare|

/-- **For the sensor's own Johnson noise the naive budget is already right:** `NEP_J = NEP_J^naive`.

The bare responsivity overstates the signal current by `1 + ℒ`, and ignoring the source's own
feedback overstates the noise current by the same `1 + ℒ`. The two omissions cancel exactly.
This is specific to a source on the thermal island; a load resistor keeps a residual factor
(`loadJohnsonNEP_eq_abs_one_sub_loopGain_mul_naive`).

Only `1 + ℒ ≠ 0` is carried, for the reason given at `responsivity_etf_correction`. -/
theorem johnsonNEP_eq_naive (m : ETFModel) (kB T : ℝ) (hL : 1 + m.loopGain ≠ 0) :
    m.johnsonNEP kB T = m.johnsonNEPNaive kB T := by
  unfold johnsonNEP johnsonNEPNaive ownJohnsonTransfer
  rw [responsivity_etf_correction m hL, abs_mul, abs_div, abs_one]
  have hL' : |1 + m.loopGain| ≠ 0 := abs_ne_zero.mpr hL
  field_simp

/-- **The own-noise Johnson NEP in closed form:** `NEP_J² = 4·k_B·T·P_J/ℒ²`, `P_J = V²/R`.

Units: `k_B·T` is an energy and `P_J` a power, so the right side is power squared per bandwidth.
At `ℒ = 0` there is no signal path and both sides are Lean's total-division `0`. -/
theorem johnsonNEP_sq_eq (m : ETFModel) {kB T : ℝ} (hR : m.R ≠ 0) (hG : m.G ≠ 0)
    (hL : 1 + m.loopGain ≠ 0) (hnnJ : 0 ≤ m.johnsonCurrentPSD kB T) :
    m.johnsonNEP kB T ^ 2 = 4 * kB * T * (m.V ^ 2 / m.R) / m.loopGain ^ 2 := by
  rw [m.johnsonNEP_eq_naive kB T hL]
  unfold johnsonNEPNaive nepOfPSD
  rw [div_pow, Real.sq_sqrt hnnJ, sq_abs]
  unfold johnsonCurrentPSD responsivityBare currentTempSlope loopGain
  rcases eq_or_ne m.V 0 with hV | hV
  · simp [hV]
  rcases eq_or_ne m.dRdT 0 with hd | hd
  · simp [hd]
  field_simp

/-- **The load-resistor Johnson NEP in closed form:**
`NEP_L² = 4·k_B·T_L·R_L·I₀²·(1−ℒ)²/ℒ²`, `I₀ = V/R`.

At `ℒ = 0` there is no signal path and both sides are Lean's total-division `0`. -/
theorem loadJohnsonNEP_sq_eq (m : ETFModel) {kB T_L R_L : ℝ} (hR : m.R ≠ 0) (hG : m.G ≠ 0)
    (hL : 1 + m.loopGain ≠ 0) (hnnL : 0 ≤ m.loadJohnsonCurrentPSD kB T_L R_L) :
    m.loadJohnsonNEP kB T_L R_L ^ 2
      = 4 * kB * T_L * R_L * (m.V / m.R) ^ 2 * (1 - m.loopGain) ^ 2 / m.loopGain ^ 2 := by
  have hresp : m.responsivityETF = -(m.V * m.dRdT) / (m.R ^ 2 * m.G * (1 + m.loopGain)) := by
    unfold responsivityETF currentTempSlope effectiveConductance
    field_simp
  unfold loadJohnsonNEP nepOfPSD
  rw [div_pow, mul_pow, Real.sq_sqrt hnnL, sq_abs, sq_abs, hresp]
  unfold loadJohnsonCurrentPSD loadJohnsonTransfer
  rcases eq_or_ne m.V 0 with hV | hV
  · simp [hV]
  rcases eq_or_ne m.dRdT 0 with hd | hd
  · simp [hd, loopGain]
  generalize hℓ : m.loopGain = ℓ at *
  have hℒ : ℓ = m.V ^ 2 * m.dRdT / (m.R ^ 2 * m.G) := by rw [← hℓ]; rfl
  have hℓ0 : ℓ ≠ 0 := by rw [hℒ]; positivity
  have hVd : m.V * m.dRdT = ℓ * (m.R ^ 2 * m.G) / m.V := by rw [hℒ]; field_simp
  rw [hVd]
  field_simp

/-- **Strong feedback removes the sensor's own Johnson noise.** As `dR/dT → ∞` at fixed `C, G, R, V`
(so `ℒ → ∞`), the input-referred own-noise power density tends to `0`. -/
theorem johnsonNEP_sq_tendsto_zero (m : ETFModel) {kB T : ℝ} (hkB : 0 < kB) (hT : 0 < T)
    (hR : 0 < m.R) (hG : 0 < m.G) (hV : m.V ≠ 0) :
    Filter.Tendsto (fun d => ({m with dRdT := d} : ETFModel).johnsonNEP kB T ^ 2)
      Filter.atTop (nhds 0) := by
  have hc : 0 < m.V ^ 2 / (m.R ^ 2 * m.G) := by positivity
  have hℓ : ∀ d, ({m with dRdT := d} : ETFModel).loopGain
      = m.V ^ 2 / (m.R ^ 2 * m.G) * d := fun d => by
    unfold loopGain; ring
  have hlim : Filter.Tendsto (fun d : ℝ => 4 * kB * T * (m.V ^ 2 / m.R)
      / (m.V ^ 2 / (m.R ^ 2 * m.G) * d) ^ 2) Filter.atTop (nhds 0) :=
    ((Filter.tendsto_pow_atTop two_ne_zero).comp
      (Filter.tendsto_id.const_mul_atTop hc)).const_div_atTop _
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with d hd
  have hpos : 0 < m.V ^ 2 / (m.R ^ 2 * m.G) * d := mul_pos hc hd
  rw [johnsonNEP_sq_eq ({m with dRdT := d} : ETFModel) hR.ne' hG.ne'
    (by rw [hℓ]; linarith) (by unfold johnsonCurrentPSD; positivity), hℓ]

/-- **Strong feedback does not remove a load resistor's Johnson noise.** In the same limit the
input-referred load density tends to `4·k_B·T_L·R_L·I₀²`, the load's own Johnson density at the
bias current, which no loop gain reduces. -/
theorem loadJohnsonNEP_sq_tendsto (m : ETFModel) {kB T_L R_L : ℝ} (hkB : 0 < kB) (hT : 0 < T_L)
    (hRL : 0 ≤ R_L) (hR : 0 < m.R) (hG : 0 < m.G) (hV : m.V ≠ 0) :
    Filter.Tendsto (fun d => ({m with dRdT := d} : ETFModel).loadJohnsonNEP kB T_L R_L ^ 2)
      Filter.atTop (nhds (4 * kB * T_L * R_L * (m.V / m.R) ^ 2)) := by
  have hc : 0 < m.V ^ 2 / (m.R ^ 2 * m.G) := by positivity
  have hℓ : ∀ d, ({m with dRdT := d} : ETFModel).loopGain
      = m.V ^ 2 / (m.R ^ 2 * m.G) * d := fun d => by
    unfold loopGain; ring
  have hinv : Filter.Tendsto (fun d : ℝ => (m.V ^ 2 / (m.R ^ 2 * m.G) * d)⁻¹)
      Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Filter.tendsto_id.const_mul_atTop hc)
  have hlim := ((hinv.sub_const 1).pow 2).const_mul (4 * kB * T_L * R_L * (m.V / m.R) ^ 2)
  rw [show 4 * kB * T_L * R_L * (m.V / m.R) ^ 2 * (0 - 1) ^ 2
    = 4 * kB * T_L * R_L * (m.V / m.R) ^ 2 by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with d hd
  have hpos : 0 < m.V ^ 2 / (m.R ^ 2 * m.G) * d := mul_pos hc hd
  rw [loadJohnsonNEP_sq_eq ({m with dRdT := d} : ETFModel) hR.ne' hG.ne'
    (by rw [hℓ]; linarith) (by unfold loadJohnsonCurrentPSD; positivity), hℓ]
  generalize m.V ^ 2 / (m.R ^ 2 * m.G) * d = ℓ at hpos ⊢
  field_simp

/-- **The two load-resistor budgets differ by exactly the factor `|1 − ℒ|`.**

    NEP_L = |1 − ℒ| · NEP_L^naive

An equality, not a direction: `loadJohnsonNEPNaive_lt_loadJohnsonNEP_iff` pins the direction. The
bare responsivity overstates the signal current by `1 + ℒ`, while the load's noise current is
rescaled by `(1−ℒ)/(1+ℒ)`; the `1 + ℒ` cancels and `|1 − ℒ|` survives.

**This factor belongs to noise sources off the thermal island.** The sensor's own Johnson noise
has no such factor (`johnsonNEP_eq_naive`).

A noise density is non-negative, so the absolute value is the right object here, but the factor
carries no stability information
(`loadJohnsonNEP_correction_magnitude_loses_stability_information`). -/
theorem loadJohnsonNEP_eq_abs_one_sub_loopGain_mul_naive (m : ETFModel) (kB T_L R_L : ℝ)
    (hL : 1 + m.loopGain ≠ 0) :
    m.loadJohnsonNEP kB T_L R_L = |1 - m.loopGain| * m.loadJohnsonNEPNaive kB T_L R_L := by
  unfold loadJohnsonNEP loadJohnsonNEPNaive loadJohnsonTransfer
  rw [responsivity_etf_correction m hL, abs_mul, abs_div]
  have hL' : |1 + m.loopGain| ≠ 0 := abs_ne_zero.mpr hL
  field_simp

/-- **The direction of the load-budget error, and its exact boundary.**

    NEP_L^naive < NEP_L   ↔   1 < |1 − ℒ|,

i.e. the naive load budget is too low for `ℒ < 0` and `ℒ > 2`, and not too low for `0 ≤ ℒ ≤ 2`. -/
theorem loadJohnsonNEPNaive_lt_loadJohnsonNEP_iff (m : ETFModel) (kB T_L R_L : ℝ)
    (hL : 1 + m.loopGain ≠ 0) (hpos : 0 < m.loadJohnsonNEPNaive kB T_L R_L) :
    m.loadJohnsonNEPNaive kB T_L R_L < m.loadJohnsonNEP kB T_L R_L
      ↔ 1 < |1 - m.loopGain| := by
  rw [loadJohnsonNEP_eq_abs_one_sub_loopGain_mul_naive m kB T_L R_L hL]
  exact lt_mul_iff_one_lt_left hpos

/-- **At `ℒ = 1` a load resistor's noise is nulled and the sensor's own is not.**

At `C = G = R = V = dR/dT = 1` with a unit load at unit temperature (`k_B = 1`), the load channel's
input-referred NEP is `0` while its naive value is `2`; the sensor's own NEP is `2`. So the null at
unit loop gain is a property of the load channel alone, and a budget that gives the sensor the
load's transfer factor reports a noiseless resistor. -/
theorem loadJohnsonNEP_null_at_unit_loopGain :
    (⟨1, 1, 1, 1, 1⟩ : ETFModel).loopGain = 1 ∧
      (⟨1, 1, 1, 1, 1⟩ : ETFModel).loadJohnsonNEP 1 1 1 = 0 ∧
      (⟨1, 1, 1, 1, 1⟩ : ETFModel).loadJohnsonNEPNaive 1 1 1 = 2 ∧
      (⟨1, 1, 1, 1, 1⟩ : ETFModel).johnsonNEP 1 1 = 2 := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  norm_num [ETFModel.loopGain, ETFModel.johnsonNEP, ETFModel.loadJohnsonNEP,
    ETFModel.loadJohnsonNEPNaive, ETFModel.ownJohnsonTransfer, ETFModel.loadJohnsonTransfer,
    ETFModel.johnsonCurrentPSD, ETFModel.loadJohnsonCurrentPSD, ETFModel.responsivityETF,
    ETFModel.responsivityBare, ETFModel.currentTempSlope, ETFModel.effectiveConductance,
    Detection.nepOfPSD, h4]

/-- Johnson-channel witness on the **relaxing** side, `ℒ = +5`: `1 + ℒ = 6 ≠ 0`, so the load-channel
correction identity applies, and `|1 − ℒ| = 4`.

Wave 1's published witnesses cannot serve here. The equal-factor condition `|1 − a| = |1 − b|`
with `a ≠ b` forces `a + b = 2`, so pairing `speedupWitness` (`ℒ = 3`) across the dichotomy forces
`ℒ = −1` — precisely the marginal point where `1 + ℒ = 0` and the correction identity is empty.
Hence this pair. -/
noncomputable def johnsonQuietWitness : ETFModel := ⟨1, 1, 1, 1, 5⟩

/-- Johnson-channel witness on the **divergent** side, `ℒ = −3`: `1 + ℒ = −2 ≠ 0`, and
`|1 − ℒ| = 4` — the same correction factor as `johnsonQuietWitness`, on the other side of
`etf_stable_iff`. -/
noncomputable def johnsonDivergentWitness : ETFModel := ⟨1, 1, 1, 1, -3⟩

theorem johnsonQuietWitness_loopGain : johnsonQuietWitness.loopGain = 5 := by
  unfold ETFModel.loopGain johnsonQuietWitness; norm_num

theorem johnsonDivergentWitness_loopGain : johnsonDivergentWitness.loopGain = -3 := by
  unfold ETFModel.loopGain johnsonDivergentWitness; norm_num

/-- **The load channel's `|1 − ℒ|` correction carries NO stability information** — the analogue of
Wave 2's `responsivity_magnitudeOnly_loses_stability_information`.

Two bias points share the correction factor `|1 − ℒ| = 4` on **opposite sides** of Wave 1's
dichotomy: `johnsonQuietWitness` (`ℒ = 5`, every perturbation decays) and
`johnsonDivergentWitness` (`ℒ = −3`, `PerturbationsDecay` fails). Both satisfy `1 + ℒ ≠ 0`, so
`loadJohnsonNEP_eq_abs_one_sub_loopGain_mul_naive` applies at each and the shared number is the
correction factor, not merely the value of an expression. Correcting a load budget is not certifying an operating point: `etf_stable_iff` remains
mandatory. -/
theorem loadJohnsonNEP_correction_magnitude_loses_stability_information :
    (1 + johnsonQuietWitness.loopGain ≠ 0 ∧ 1 + johnsonDivergentWitness.loopGain ≠ 0) ∧
      |1 - johnsonQuietWitness.loopGain| = |1 - johnsonDivergentWitness.loopGain| ∧
      johnsonQuietWitness.PerturbationsDecay ∧ ¬ johnsonDivergentWitness.PerturbationsDecay := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [johnsonQuietWitness_loopGain]; norm_num
  · rw [johnsonDivergentWitness_loopGain]; norm_num
  · rw [johnsonQuietWitness_loopGain, johnsonDivergentWitness_loopGain]
    norm_num
  · rw [etf_stable_iff _ (by norm_num [johnsonQuietWitness]) (by norm_num [johnsonQuietWitness]),
      johnsonQuietWitness_loopGain]
    norm_num
  · rw [etf_stable_iff _ (by norm_num [johnsonDivergentWitness])
      (by norm_num [johnsonDivergentWitness]), johnsonDivergentWitness_loopGain]
    norm_num

/-- **The load-budget error at the published bias point, as a rational number.** At Wave 1's
`speedupWitness` (`ℒ = 3`) the naive load-resistor budget is low by exactly a factor of **2**, for
every load resistance and temperature. The sensor's own Johnson budget there is exact
(`johnsonNEP_eq_naive`). -/
theorem speedupWitness_loadJohnsonNEP_double (kB T_L R_L : ℝ) :
    speedupWitness.loadJohnsonNEP kB T_L R_L
      = 2 * speedupWitness.loadJohnsonNEPNaive kB T_L R_L := by
  rw [loadJohnsonNEP_eq_abs_one_sub_loopGain_mul_naive speedupWitness kB T_L R_L
    (by rw [speedupWitness_loopGain]; norm_num), speedupWitness_loopGain]
  norm_num

/-! ## Quadrature composition — 6EB's algebra, consumed -/

/-- **The two-channel bolometer NEP family**, indexed so it plugs directly into 6EB's
`nep_quadrature_two`: channel `0` is phonon, channel `1` is the sensor's own Johnson
noise. A series load resistor is a third channel, `bolometerLoadNEP`. -/
noncomputable def bolometerNEP (m : ETFModel) (kB T : ℝ) : Fin 2 → ℝ
  | 0 => m.phononNEP kB T
  | 1 => m.johnsonNEP kB T

/-- **The composed bolometer noise floor**, in the form a budget table is written in:

    σ_out / H(0)  =  √(NEP_ph² + NEP_J²) · √ENBW(h)

Quadrature itself is 6EB's `nep_quadrature_two`, consumed with its `IsUncorrelatedAt` hypothesis
intact (`Detection.quadrature_uncorrelated_hypothesis_load_bearing` already witnesses that `hindep`
cannot be dropped).

What this theorem adds over `nep_quadrature_two` is one specific thing, stated without
embellishment: 6EB's `hwhite` for the phonon channel asks for whiteness at the **squared NEP**,
and that precondition is discharged here from `0 < kB`, `0 < T`, `0 < G` — the *physical* binders
— through `phononPSD_pos` and `isWhite_of_thermalFluctuationLimited`, rather than being passed
through as an abstract non-negativity hypothesis. The `IsThermalFluctuationLimited` wrapper is a
naming convenience on top of that (it unfolds to `IsWhiteFilteredVariance` at the phonon PSD) and
is not itself content. *(Claim narrowed 2026-07-29 after adversarial review, which correctly
objected that "a consumer states physics, not spectral algebra" is not earned by an
abbreviation.)* -/
theorem bolometer_nep_floor (m : ETFModel) {kB T Tw : ℝ} {Vtot : (ℝ → ℝ) → ℝ}
    {V : Fin 2 → (ℝ → ℝ) → ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hG : 0 < m.G)
    (hindep : IsUncorrelatedAt Finset.univ Vtot V)
    (hphonon : IsThermalFluctuationLimited (V 0) m kB T Tw)
    (hjohnson : IsWhiteFilteredVariance (V 1) (m.johnsonNEP kB T ^ 2) Tw)
    (h : ℝ → ℝ) (hDC : (∫ x in (0:ℝ)..Tw, h x) ≠ 0) :
    Real.sqrt (Vtot h / (∫ x in (0:ℝ)..Tw, h x) ^ 2)
      = Real.sqrt (m.phononNEP kB T ^ 2 + m.johnsonNEP kB T ^ 2) * Real.sqrt (enbw h Tw) := by
  have hwhite : ∀ i, IsWhiteFilteredVariance (V i) (m.bolometerNEP kB T i ^ 2) Tw := by
    intro i
    match i with
    | 0 => exact isWhite_of_thermalFluctuationLimited hphonon (m.phononPSD_pos hkB hT hG).le
    | 1 => exact hjohnson
  exact nep_quadrature_two hindep hwhite h hDC

/-- **The Johnson NEP is the spectral NEP of the input-referred Johnson PSD.**

    NEP_J = √( S_I · |1/(1+ℒ)|² / R_etf² )

i.e. referring the Johnson *current* PSD to the input plane through the transfer factor and the
ETF responsivity, and then taking 6EB's `nepOfPSD`, gives exactly `johnsonNEP`. Needs
`0 ≤ S_I` — this is `√(a·b²/c²) = √a·|b|/|c|`, not a definitional unfolding — and it is what lets
the screen below be phrased on **NEPs** in 6EB's own functional rather than on their squares. -/
theorem johnsonNEP_eq_nepOfPSD (m : ETFModel) {kB T : ℝ}
    (hnnJ : 0 ≤ m.johnsonCurrentPSD kB T) :
    m.johnsonNEP kB T
      = nepOfPSD (m.johnsonCurrentPSD kB T * m.ownJohnsonTransfer ^ 2
          / m.responsivityETF ^ 2) := by
  unfold johnsonNEP nepOfPSD
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul hnnJ, Real.sqrt_sq_eq_abs,
    Real.sqrt_sq_eq_abs]

/-- **The phonon-limited screen, as an `iff` on the NEPs** — the analogue of 6EB's
`shotLimited_iff_psd_lt`, and a decision procedure on a budget rather than a one-way heuristic.

A thermal detector is **phonon-limited** exactly when the input-referred Johnson PSD falls below
the phonon PSD. Both sides are in the same one-sided convention, and the Johnson side carries its
transfer factor and responsivity referral explicitly — so this is the comparison a budget table
can be checked against, not a qualitative claim.

**Stated on NEPs, not on NEP².** The earlier NEP² form was a *definitional unfolding*: after
`nepOfPSD` is expanded, `NEP_J² = S_I·tr²/R_etf²` and `NEP_ph² = S_ph` are literally the same
reals as the two sides of the right-hand comparison, so the biconditional held for arbitrary reals
with no `ETFModel` content at all. Comparing the NEPs instead restores the substance — the
`Real.sqrt` monotonicity of `Real.sqrt_lt_sqrt_iff`, exactly as 6EB's `shotLimited_iff_psd_lt`
does. *(Restated 2026-07-29 after adversarial review.)*

Shipped in place of the two `x² ≤ x² + y²` orderings the roadmap's "monotone consequences" would
literally have licensed: those are true of any reals and carry no bolometric content, whereas this
separates the two physical regimes.

**Minimal hypotheses.** Only non-negativity of the Johnson *current* PSD is carried. No
`responsivityETF ≠ 0` binder: at `R_etf = 0` both sides collapse to `0 < phononPSD` identically.
No `0 ≤ phononPSD` binder either (dropped 2026-07-29): if the phonon PSD were negative then
`phononNEP` is Lean's `√(negative) = 0` while the input-referred Johnson PSD is non-negative, so
both sides are false and the equivalence still holds. -/
theorem phononLimited_iff_psd_lt (m : ETFModel) {kB T : ℝ}
    (hnnJ : 0 ≤ m.johnsonCurrentPSD kB T) :
    m.johnsonNEP kB T < m.phononNEP kB T
      ↔ m.johnsonCurrentPSD kB T * m.ownJohnsonTransfer ^ 2 / m.responsivityETF ^ 2
          < m.phononPSD kB T := by
  rw [m.johnsonNEP_eq_nepOfPSD hnnJ]
  unfold phononNEP nepOfPSD
  exact Real.sqrt_lt_sqrt_iff (by positivity)

/-- **The phonon-limited regime is INHABITED** — a concrete bias point at which the screen fires.

Wave 1's published `speedupWitness` (`C=G=R=V=1`, `dR/dT=3`, hence `ℒ = 3`, `R_etf = −3/4`,
`ownJohnsonTransfer = 1/4`) at `k_B = T = 1`: the input-referred Johnson PSD is
`4·(1/16)/(9/16) = 4/9`, comfortably under the phonon PSD `4`. So the detector is
phonon-limited — the irreducible thermal-fluctuation channel dominates.

Without a witness the `iff` above would be an empty decision procedure; 6EB's `shotLimited_witness`
says exactly this about its own crossover screen and is the precedent followed here. Reusing an
already-published Wave-1 bias point rather than minting a convenient new one keeps the claim tied
to a model whose stability verdict is already a theorem. -/
theorem phononLimited_witness :
    speedupWitness.johnsonNEP 1 1 < speedupWitness.phononNEP 1 1 := by
  rw [speedupWitness.phononLimited_iff_psd_lt (by
    unfold johnsonCurrentPSD speedupWitness; norm_num)]
  unfold johnsonCurrentPSD ownJohnsonTransfer phononPSD responsivityETF currentTempSlope
    effectiveConductance loopGain speedupWitness
  norm_num

/-- **The `0 < R` hypothesis is load-bearing for the screen — and dropping it is OPTIMISTIC.**

A model with `R = 0` is certified **phonon-limited** by `phononLimited_iff_psd_lt`, for any
positive phonon PSD, because Lean's total division reports a *vanishing* Johnson PSD
(`johnsonCurrentPSD_of_R_eq_zero`) — a noise-free Johnson channel. The verdict is junk, and it is
junk in the direction that flatters the detector, which is why it is disclosed as a theorem rather
than left implicit.

Same shape as Wave 1's `loopGain_R_hypothesis_load_bearing`, and the reason
`bolometer_nep_floor` and `bolometer_error_floor` are stated over the *phonon* channel's physical
positivity hypotheses rather than over an abstract PSD. -/
theorem phononLimited_R_hypothesis_load_bearing (m : ETFModel) {kB T : ℝ}
    (hR : m.R = 0) (hph : 0 < m.phononPSD kB T) :
    m.johnsonNEP kB T < m.phononNEP kB T := by
  rw [m.phononLimited_iff_psd_lt (by rw [m.johnsonCurrentPSD_of_R_eq_zero kB T hR])]
  rw [m.johnsonCurrentPSD_of_R_eq_zero kB T hR]
  simpa using hph

/-- **The composed PSD is positive at any physical bias point** — discharged from the physical
hypotheses (`0 < kB`, `0 < T`, `0 < G`) rather than assumed, which is what makes the capstone
below carry content instead of forwarding an abstract positivity binder. -/
theorem bolometer_psd_pos (m : ETFModel) {kB T : ℝ} (hkB : 0 < kB) (hT : 0 < T) (hG : 0 < m.G) :
    0 < m.phononNEP kB T ^ 2 + m.johnsonNEP kB T ^ 2 := by
  have hph : 0 < m.phononNEP kB T ^ 2 := by
    rw [m.phononNEP_sq (m.phononPSD_pos hkB hT hG).le]
    exact m.phononPSD_pos hkB hT hG
  nlinarith [sq_nonneg (m.johnsonNEP kB T)]

/-! ## The capstone: the composed detector error floor -/

/-- **The capstone of the `6E*` detector stack.**

For a thermal detector of this linearized class, with total input-referred noise PSD
`S₀ = NEP_ph² + NEP_J²`, read out through **any** admissible single-shot filter and classified by
**any** threshold: the average assignment error is at least `Q(budget/2)`, where the budget is
6EB's filter-free matched-filter budget at the template `s`.

Everything upstream is consumed, nothing re-derived: 6EB's `error_floor_from_budget` (hence 6EA's
`avgError_ge_gaussianQ_sharp`) supplies the floor, and the noise scale entering it is this wave's
quadrature-composed bolometer PSD. The device identification (`hμ`, `hσV`) and the whiteness of
the composed channel (`hwhite`) remain the consumer's declared hypotheses.

The **positivity of the composed noise scale is discharged here** from the physical hypotheses
`0 < kB`, `0 < T`, `0 < G` (via `bolometer_psd_pos`) rather than taken as an abstract binder — so
the capstone is a composition of this wave's physics with 6EB's bound, not a forwarder.

This is what makes the layer a *ceiling*: it is stated against the best possible linear readout,
so no cleverer filter and no better threshold can beat it. -/
theorem bolometer_error_floor (m : ETFModel) {kB T Tw : ℝ} {Vtot : (ℝ → ℝ) → ℝ}
    {V : Fin 2 → (ℝ → ℝ) → ℝ}
    {s hf : ℝ → ℝ} {μ₀ μ₁ σ t : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hG : 0 < m.G)
    (hindep : IsUncorrelatedAt Finset.univ Vtot V)
    (hphonon : IsThermalFluctuationLimited (V 0) m kB T Tw)
    (hjohnson : IsWhiteFilteredVariance (V 1) (m.johnsonNEP kB T ^ 2) Tw)
    (hTw : 0 ≤ Tw)
    (hadm : IsAdmissibleFilter Tw s hf)
    (hs : IntervalIntegrable (fun x => s x ^ 2) volume 0 Tw)
    (hσ : 0 < σ) (hμle : μ₀ ≤ μ₁)
    (hμ : μ₁ - μ₀ = ∫ x in (0:ℝ)..Tw, hf x * s x) (hσV : σ = Real.sqrt (Vtot hf)) :
    gaussianQ (matchedBudget (m.phononNEP kB T ^ 2 + m.johnsonNEP kB T ^ 2) Tw s / 2)
      ≤ avgAssignmentError (thrErr0 μ₀ σ t) (thrErr1 μ₁ σ t) := by
  -- the composed whiteness is DERIVED from the two channels via 6EB's quadrature algebra,
  -- so `IsUncorrelatedAt` — the hypothesis 6EB proved non-droppable — is in the binder list
  have hch : ∀ i, IsWhiteFilteredVariance (V i) (m.bolometerNEP kB T i ^ 2) Tw := by
    intro i
    match i with
    | 0 => exact isWhite_of_thermalFluctuationLimited hphonon (m.phononPSD_pos hkB hT hG).le
    | 1 => exact hjohnson
  have hwhite : IsWhiteFilteredVariance Vtot
      (m.phononNEP kB T ^ 2 + m.johnsonNEP kB T ^ 2) Tw := by
    have := nep_quadrature_add hindep (fun i _ => hch i)
    simpa [Fin.sum_univ_two, bolometerNEP] using this
  exact error_floor_from_budget hwhite (m.bolometer_psd_pos hkB hT hG) hTw hadm hs hσ hμle hμ hσV

/-! ## The irreducible floor: what no detector of this class can beat -/

/-- **The universal thermal-fluctuation floor: any readout whose noise is at least phonon-limited.**

For a readout whose composed input-referred noise is white with one-sided PSD `S₀`, and whose `S₀`
is **at least** the thermal-fluctuation PSD `NEP_ph²` — with *no* assumption about what the
remaining noise is, or whether there is any at all — the average assignment error is at least
`Q(B(NEP_ph²)/2)`, the floor computed from the phonon channel **alone**.

The engine is 6EB's `matchedBudget_antitone_psd`: a smaller PSD yields a *larger* deflection
budget, and `gaussianQ_antitone` turns a larger budget into a *smaller* error floor — so
evaluating the floor at the phonon PSD alone is valid for every detector at or above it, and the
resulting bound mentions no other channel.

This is the statement that makes the thermal-fluctuation channel *irreducible* rather than merely
present: improving, or entirely removing, every other noise source cannot push the error below
this value. `phonon_only_error_floor` below instantiates it at this wave's two-channel bolometer;
the strength of the present form is that it does not need the detector to be that bolometer. -/
theorem phonon_floor_of_psd_ge (m : ETFModel) {kB T Tw S₀ : ℝ} {Vtot : (ℝ → ℝ) → ℝ}
    {s hf : ℝ → ℝ} {μ₀ μ₁ σ t : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hG : 0 < m.G)
    (hwhite : IsWhiteFilteredVariance Vtot S₀ Tw)
    (hge : m.phononNEP kB T ^ 2 ≤ S₀)
    (hTw : 0 ≤ Tw) (hadm : IsAdmissibleFilter Tw s hf)
    (hs : IntervalIntegrable (fun x => s x ^ 2) volume 0 Tw)
    (hσ : 0 < σ) (hμle : μ₀ ≤ μ₁)
    (hμ : μ₁ - μ₀ = ∫ x in (0:ℝ)..Tw, hf x * s x) (hσV : σ = Real.sqrt (Vtot hf)) :
    gaussianQ (matchedBudget (m.phononNEP kB T ^ 2) Tw s / 2)
      ≤ avgAssignmentError (thrErr0 μ₀ σ t) (thrErr1 μ₁ σ t) := by
  have hph : 0 < m.phononNEP kB T ^ 2 := by
    rw [m.phononNEP_sq (m.phononPSD_pos hkB hT hG).le]
    exact m.phononPSD_pos hkB hT hG
  have hbud : matchedBudget S₀ Tw s ≤ matchedBudget (m.phononNEP kB T ^ 2) Tw s :=
    matchedBudget_antitone_psd hph hge s
  refine le_trans (gaussianQ_antitone (show matchedBudget S₀ Tw s / 2
    ≤ matchedBudget (m.phononNEP kB T ^ 2) Tw s / 2 by linarith)) ?_
  exact error_floor_from_budget hwhite (lt_of_lt_of_le hph hge) hTw hadm hs hσ hμle hμ hσV

/-- **THE PHASE'S THESIS, AS A THEOREM: even a Johnson-noise-free detector of this class cannot
beat the thermal-fluctuation floor.**

    Q( B(NEP_ph²) / 2 )  ≤  average assignment error

for a thermal detector of the stated linearized class, read out through **any** admissible
single-shot filter and classified by **any** threshold — with the Johnson channel *deleted from
the bound*. It appears in the hypotheses only to build the detector's actual noise; it does not
appear in the conclusion, and the conclusion is unchanged if it vanishes.

The roadmap's Wave-3 "Why" promises that *"no thermal detector of this linearized class beats
this NEP floor at a stated bias point"* becomes a theorem. `bolometer_error_floor` alone does not
deliver that: its budget is the **composed** `NEP_ph² + NEP_J²`, so it is a statement about a
detector that *has* Johnson noise, and a reader could reasonably ask whether a quieter readout
escapes it. This theorem answers that: it does not, because the phonon channel enters the heat
balance at the point the signal does. *(Shipped 2026-07-29; the gap was found by adversarial
review, which observed that the phase's headline claim was prose rather than a declaration.)*

Route: this wave's quadrature composition supplies the whiteness (via `nep_quadrature_add`, so
`IsUncorrelatedAt` stays in the binder list), the trivial ordering `NEP_ph² ≤ NEP_ph² + NEP_J²`
supplies the hypothesis of `phonon_floor_of_psd_ge`, and 6EB's `matchedBudget_antitone_psd`
composed with 6EA's `gaussianQ_antitone` does the rest. Note which ordering it is: the roadmap's
"monotone consequences" `x² ≤ x² + y²` — declined at Wave 3's close as carrying no bolometric
content on its own — turns out to be *exactly* the step that makes the thesis provable once it is
composed with the budget's antitonicity. It is content-free as a theorem and load-bearing as a
lemma; both readings were right. -/
theorem phonon_only_error_floor (m : ETFModel) {kB T Tw : ℝ} {Vtot : (ℝ → ℝ) → ℝ}
    {V : Fin 2 → (ℝ → ℝ) → ℝ}
    {s hf : ℝ → ℝ} {μ₀ μ₁ σ t : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hG : 0 < m.G)
    (hindep : IsUncorrelatedAt Finset.univ Vtot V)
    (hphonon : IsThermalFluctuationLimited (V 0) m kB T Tw)
    (hjohnson : IsWhiteFilteredVariance (V 1) (m.johnsonNEP kB T ^ 2) Tw)
    (hTw : 0 ≤ Tw)
    (hadm : IsAdmissibleFilter Tw s hf)
    (hs : IntervalIntegrable (fun x => s x ^ 2) volume 0 Tw)
    (hσ : 0 < σ) (hμle : μ₀ ≤ μ₁)
    (hμ : μ₁ - μ₀ = ∫ x in (0:ℝ)..Tw, hf x * s x) (hσV : σ = Real.sqrt (Vtot hf)) :
    gaussianQ (matchedBudget (m.phononNEP kB T ^ 2) Tw s / 2)
      ≤ avgAssignmentError (thrErr0 μ₀ σ t) (thrErr1 μ₁ σ t) := by
  have hch : ∀ i, IsWhiteFilteredVariance (V i) (m.bolometerNEP kB T i ^ 2) Tw := by
    intro i
    match i with
    | 0 => exact isWhite_of_thermalFluctuationLimited hphonon (m.phononPSD_pos hkB hT hG).le
    | 1 => exact hjohnson
  have hwhite : IsWhiteFilteredVariance Vtot
      (m.phononNEP kB T ^ 2 + m.johnsonNEP kB T ^ 2) Tw := by
    have := nep_quadrature_add hindep (fun i _ => hch i)
    simpa [Fin.sum_univ_two, bolometerNEP] using this
  exact m.phonon_floor_of_psd_ge hkB hT hG hwhite
    (by nlinarith [sq_nonneg (m.johnsonNEP kB T)]) hTw hadm hs hσ hμle hμ hσV

/-! ## A series load resistor as a third channel -/

/-- **The three-channel NEP family**: phonon, the sensor's own Johnson noise, and the Johnson noise
of a series load of resistance `R_L` at temperature `T_L`. -/
noncomputable def bolometerLoadNEP (m : ETFModel) (kB T T_L R_L : ℝ) : Fin 3 → ℝ
  | 0 => m.phononNEP kB T
  | 1 => m.johnsonNEP kB T
  | 2 => m.loadJohnsonNEP kB T_L R_L

/-- **The composed error floor with a noisy load.** The two-channel floor `bolometer_error_floor`
with the load's `NEP_L²` added to the noise power. The three channels are uncorrelated by
hypothesis and each is white at its own input-referred density. -/
theorem bolometer_load_error_floor (m : ETFModel) {kB T T_L R_L Tw : ℝ} {Vtot : (ℝ → ℝ) → ℝ}
    {V : Fin 3 → (ℝ → ℝ) → ℝ}
    {s hf : ℝ → ℝ} {μ₀ μ₁ σ t : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hG : 0 < m.G)
    (hindep : IsUncorrelatedAt Finset.univ Vtot V)
    (hphonon : IsThermalFluctuationLimited (V 0) m kB T Tw)
    (hjohnson : IsWhiteFilteredVariance (V 1) (m.johnsonNEP kB T ^ 2) Tw)
    (hload : IsWhiteFilteredVariance (V 2) (m.loadJohnsonNEP kB T_L R_L ^ 2) Tw)
    (hTw : 0 ≤ Tw)
    (hadm : IsAdmissibleFilter Tw s hf)
    (hs : IntervalIntegrable (fun x => s x ^ 2) volume 0 Tw)
    (hσ : 0 < σ) (hμle : μ₀ ≤ μ₁)
    (hμ : μ₁ - μ₀ = ∫ x in (0:ℝ)..Tw, hf x * s x) (hσV : σ = Real.sqrt (Vtot hf)) :
    gaussianQ (matchedBudget (m.phononNEP kB T ^ 2 + m.johnsonNEP kB T ^ 2
        + m.loadJohnsonNEP kB T_L R_L ^ 2) Tw s / 2)
      ≤ avgAssignmentError (thrErr0 μ₀ σ t) (thrErr1 μ₁ σ t) := by
  have hch : ∀ i, IsWhiteFilteredVariance (V i) (m.bolometerLoadNEP kB T T_L R_L i ^ 2) Tw := by
    intro i
    match i with
    | 0 => exact isWhite_of_thermalFluctuationLimited hphonon (m.phononPSD_pos hkB hT hG).le
    | 1 => exact hjohnson
    | 2 => exact hload
  have hwhite : IsWhiteFilteredVariance Vtot (m.phononNEP kB T ^ 2 + m.johnsonNEP kB T ^ 2
      + m.loadJohnsonNEP kB T_L R_L ^ 2) Tw := by
    have := nep_quadrature_add hindep (fun i _ => hch i)
    simpa [Fin.sum_univ_three, bolometerLoadNEP] using this
  exact error_floor_from_budget hwhite
    (add_pos_of_pos_of_nonneg (m.bolometer_psd_pos hkB hT hG) (sq_nonneg _))
    hTw hadm hs hσ hμle hμ hσV

/-! ## What the wrong transfer factor does to the floor -/

/-- The Gaussian floor is strictly monotone in the noise PSD, given a signal-carrying template. -/
theorem gaussianQ_matchedBudget_lt_iff {S S' Tw : ℝ} {s : ℝ → ℝ} (hS : 0 < S) (hS' : 0 < S')
    (hE : 0 < ∫ x in (0:ℝ)..Tw, s x ^ 2) :
    gaussianQ (matchedBudget S Tw s / 2) < gaussianQ (matchedBudget S' Tw s / 2) ↔ S < S' := by
  have key : ∀ {a b : ℝ}, 0 < a → a < b →
      gaussianQ (matchedBudget a Tw s / 2) < gaussianQ (matchedBudget b Tw s / 2) := by
    intro a b ha hab
    refine gaussianQ_strictAnti ?_
    have : matchedBudget b Tw s < matchedBudget a Tw s := by
      have hb : 0 < b := ha.trans hab
      unfold matchedBudget
      refine Real.sqrt_lt_sqrt (by positivity) ?_
      gcongr
    linarith
  refine ⟨fun h => ?_, key hS⟩
  by_contra hle
  rcases (not_lt.mp hle).lt_or_eq with h' | h'
  · exact absurd h (key hS' h').le.not_gt
  · rw [h'] at h; exact lt_irrefl _ h

/-- **Giving the sensor the load's transfer factor puts the floor too HIGH iff `ℒ < 0` or `ℒ > 2`.**

The left side is the two-channel floor with the sensor's own Johnson noise. The right side is the
same floor with that noise scaled by `|1 − ℒ|`, which is what the load factor `(1−ℒ)/(1+ℒ)` yields
when applied to the sensor's own source. A floor stated too high is an overclaim: it declares
impossible a detector that is not. -/
theorem loadTransfer_misassigned_floor_gt_iff (m : ETFModel) {kB T Tw : ℝ} {s : ℝ → ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hG : 0 < m.G) (hJ : 0 < m.johnsonNEP kB T)
    (hE : 0 < ∫ x in (0:ℝ)..Tw, s x ^ 2) :
    gaussianQ (matchedBudget (m.phononNEP kB T ^ 2 + m.johnsonNEP kB T ^ 2) Tw s / 2)
        < gaussianQ (matchedBudget (m.phononNEP kB T ^ 2
            + (|1 - m.loopGain| * m.johnsonNEP kB T) ^ 2) Tw s / 2)
      ↔ m.loopGain < 0 ∨ 2 < m.loopGain := by
  have hph : 0 < m.phononNEP kB T ^ 2 := by
    rw [m.phononNEP_sq (m.phononPSD_pos hkB hT hG).le]
    exact m.phononPSD_pos hkB hT hG
  have hJ2 : 0 < m.johnsonNEP kB T ^ 2 := by positivity
  rw [gaussianQ_matchedBudget_lt_iff (by positivity) (by positivity) hE, add_lt_add_iff_left,
    mul_pow, sq_abs, lt_mul_iff_one_lt_left hJ2]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hc.1 (sub_nonneg.mpr hc.2)]
  · rintro (h | h) <;> nlinarith

/-- **…and too LOW iff `0 < ℒ < 2`.** At `ℒ = 1` the misassigned Johnson term vanishes entirely and
only the phonon floor is left. -/
theorem loadTransfer_misassigned_floor_lt_iff (m : ETFModel) {kB T Tw : ℝ} {s : ℝ → ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hG : 0 < m.G) (hJ : 0 < m.johnsonNEP kB T)
    (hE : 0 < ∫ x in (0:ℝ)..Tw, s x ^ 2) :
    gaussianQ (matchedBudget (m.phononNEP kB T ^ 2
            + (|1 - m.loopGain| * m.johnsonNEP kB T) ^ 2) Tw s / 2)
        < gaussianQ (matchedBudget (m.phononNEP kB T ^ 2 + m.johnsonNEP kB T ^ 2) Tw s / 2)
      ↔ 0 < m.loopGain ∧ m.loopGain < 2 := by
  have hph : 0 < m.phononNEP kB T ^ 2 := by
    rw [m.phononNEP_sq (m.phononPSD_pos hkB hT hG).le]
    exact m.phononPSD_pos hkB hT hG
  have hJ2 : 0 < m.johnsonNEP kB T ^ 2 := by positivity
  rw [gaussianQ_matchedBudget_lt_iff (by positivity) (by positivity) hE, add_lt_add_iff_left,
    mul_pow, sq_abs, mul_lt_iff_lt_one_left hJ2]
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg (m.loopGain), sq_nonneg (m.loopGain - 2)]
  · rintro ⟨h0, h2⟩
    nlinarith [mul_pos h0 (sub_pos.mpr h2)]

end ETFModel

end SKEFTHawking.Electrothermal
