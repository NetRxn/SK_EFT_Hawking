/-
# Linear-response Gaussian rate functions

The Gaussian function `I(W) = (W - β·σ²/2)² / (2·σ²)` for the work, its form for the entropy
production `s = β·W`, and the algebra of their symmetries.

  1. `LDPLinearResponseData`: an inverse temperature `β > 0` and a variance `σ² > 0`.
  2. `linearResponseEmissionScheme`: the emission scheme with `σ(W) = β·W` and the function above.
     Its `I` has the symmetry for work, `I(W) - I(-W) = -β·W`.
  3. `linearResponseRateFunction_σForm`: the same rate function in the variable `s = β·W`. It is the
     Gaussian function of mean `β²·σ²/2` and variance `β²·σ²`, it is nonnegative, and it vanishes
     exactly at its mean. It has the symmetry `I(-s) - I(s) = s` for entropy production.
  4. The symmetry for functions that are not Gaussian (`WFormGC_iff_linear_bias_plus_even`) and the
     class `IsLDPRateFunction`.

These are statements about functions. That the Gaussian function is the rate function of a family of
measures is `SKEFTHawking.LDP.hasLDP_linearResponse` for work and
`SKEFTHawking.LDP.hasLDP_entropyProduction` for entropy production.

References:
- `SKEFTHawking.CrooksAnalogHawking.AnalogHawkingBiconditional` (Stage 2-3)
- `SKEFTHawking.CrooksAnalogHawking.SKEFTGallavottiCohen` (Stage 4)
- `SKEFTHawking.CrooksAnalogHawking.HorizonDetailedBalance` (Stage 1)
- Falasco–Esposito Rev. Mod. Phys. 97, 015002 (2025) — discrete-time LDP
- Crooks, PRE 60, 2721 (1999); Jarzynski, PRL 78, 2690 (1997)
-/
import SKEFTHawking.CrooksAnalogHawking.AnalogHawkingBiconditional
import SKEFTHawking.CrooksAnalogHawking.SKEFTGallavottiCohen
import SKEFTHawking.CrooksAnalogHawking.HorizonDetailedBalance
import SKEFTHawking.CrooksAnalogHawking.GallavottiCohen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SKEFTHawking.CrooksAnalogHawking

open SKEFTHawking.QuantumCrooks

/-! ## §1. The Stage-5 LDP linear-response data structure. -/

/--
**FDT-pinned linear-response Gaussian rate function data.**

Bundles the substrate's inverse temperature β and rate-function variance σ²
together with positivity witnesses. Any positive `(β, σ²)` gives a Gaussian
function with the symmetry for work, `LDPLinearResponseData.gcCompatible_W_form`.
-/
structure LDPLinearResponseData where
  /-- Inverse temperature β. -/
  β : ℝ
  /-- Rate-function variance σ². -/
  σ_sq : ℝ
  /-- β positivity (physical inverse temperature). -/
  β_pos : 0 < β
  /-- σ² positivity (non-trivial noise; FDT-pinned mean β·σ²/2 ≠ 0). -/
  σ_sq_pos : 0 < σ_sq

/-- The σ² is non-zero; useful for `field_simp`. -/
theorem LDPLinearResponseData.σ_sq_ne_zero (D : LDPLinearResponseData) :
    D.σ_sq ≠ 0 :=
  D.σ_sq_pos.ne'

/-! ## §2. W-form Gallavotti–Cohen on the linear-response data. -/

/--
**The data's linear-response rate function satisfies W-form GC at its β.**

Direct application of `linearResponseRateFunction_satisfies_WFormGC` from
the Stage-4 `SKEFTGallavottiCohen.lean` module to the data's positive σ²
witness. Substantive Stage-5 content: any LDP linear-response substrate
satisfies the W-form fluctuation-theorem symmetry at its inverse
temperature.
-/
theorem LDPLinearResponseData.gcCompatible_W_form (D : LDPLinearResponseData) :
    WFormGallavottiCohen D.β
      (linearResponseRateFunction D.β D.σ_sq) :=
  linearResponseRateFunction_satisfies_WFormGC D.β D.σ_sq D.σ_sq_ne_zero

/-! ## §3. The canonical linear-response emission scheme. -/

/--
**The canonical analog-Hawking emission scheme constructed from
LDP linear-response data.**

Builds the `AnalogHawkingEmissionScheme` bundle with:
  - `P_F = P_R = WorkDistribution.zero` (substrate-level placeholder;
    the substantive content lives in σ and I).
  - `σ(W) = β · W` (linear-response entropy production; FDT-consistent).
  - `I = linearResponseRateFunction β σ²` (FDT-pinned Gaussian rate).
  - `satisfies_HDB` holds because both distributions are zero.
-/
noncomputable def linearResponseEmissionScheme
    (D : LDPLinearResponseData) : AnalogHawkingEmissionScheme where
  P_F := WorkDistribution.zero
  P_R := WorkDistribution.zero
  σ := fun W => D.β * W
  satisfies_HDB := by
    -- HorizonDetailedBalance P_F P_R σ for P_F = P_R = zero, any σ:
    -- ∀ W, P_F.P W = exp(σ W) · P_R.P (-W)
    -- Both sides 0 (zero distribution); 0 = exp(...) · 0 = 0 ✓
    intro W
    simp [WorkDistribution.zero]
  I := linearResponseRateFunction D.β D.σ_sq

/-! ## §4. The sign of the entropy functional: σ(W) = β·W ≥ 0 for W ≥ 0. -/

/-- The entropy functional `σ(W) = β·W` of the scheme is nonnegative for `W ≥ 0`, because `β > 0`.
This is the sign of a linear function. It is not a second law: nothing is said about which works
occur. -/
theorem linearResponseEmissionScheme_monotonicityCompatible
    (D : LDPLinearResponseData) :
    monotonicityCompatibleEmission (linearResponseEmissionScheme D) := by
  intro W hW
  unfold linearResponseEmissionScheme
  exact mul_nonneg D.β_pos.le hW

/-! ## §5. The symmetry for work -/

/--
**Direct W-form GC for the linear-response emission scheme.**

The scheme's `I` (FDT-pinned Gaussian rate) satisfies W-form GC at β by
`LDPLinearResponseData.gcCompatible_W_form`. -/
theorem linearResponseEmissionScheme_WFormGC
    (D : LDPLinearResponseData) :
    WFormGallavottiCohen D.β (linearResponseEmissionScheme D).I :=
  D.gcCompatible_W_form

/-! ## §5.1. The rate function for entropy production -/

/-- **The linear-response rate function in the entropy production `s = β·W`.** It is the function
`linearResponseRateFunction` of the work at `W = s/β`, without a change of sign. -/
noncomputable def linearResponseRateFunction_σForm
    (β σ_sq : ℝ) (s : ℝ) : ℝ :=
  linearResponseRateFunction β σ_sq (s / β)

/-- In the variable `s = β·W` the function is again a linear-response function, at inverse
temperature `1` and variance `β²·σ²`. Its mean `β²·σ²/2` is half its variance. -/
theorem linearResponse_entropyRate_eq {β : ℝ} (hβ : β ≠ 0) (σ_sq s : ℝ) :
    linearResponseRateFunction_σForm β σ_sq s =
      linearResponseRateFunction 1 (β ^ 2 * σ_sq) s := by
  have h : s / β - β * σ_sq / 2 = (s - 1 * (β ^ 2 * σ_sq) / 2) / β := by field_simp
  rw [linearResponseRateFunction_σForm, linearResponseRateFunction, linearResponseRateFunction, h,
    div_pow, div_div]
  congr 1
  ring

/-- The rate function for entropy production has the Gallavotti-Cohen symmetry
`I(-s) - I(s) = s`. -/
theorem linearResponseRateFunction_σForm_satisfies_GC
    (D : LDPLinearResponseData) :
    GallavottiCohenSymmetry (linearResponseRateFunction_σForm D.β D.σ_sq) :=
  WFormGallavottiCohen.to_σForm D.β_pos.ne'
    (linearResponseRateFunction_satisfies_WFormGC D.β D.σ_sq D.σ_sq_ne_zero)

/-- The function is nonnegative, as a rate function must be. -/
theorem linearResponse_entropyRate_nonneg (D : LDPLinearResponseData) (s : ℝ) :
    0 ≤ linearResponseRateFunction_σForm D.β D.σ_sq s :=
  div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two D.σ_sq_pos.le)

/-- The function vanishes exactly at the mean entropy production `β²·σ²/2`, which is positive. -/
theorem linearResponse_entropyRate_eq_zero_iff (D : LDPLinearResponseData) (s : ℝ) :
    linearResponseRateFunction_σForm D.β D.σ_sq s = 0 ↔ s = D.β ^ 2 * D.σ_sq / 2 := by
  have hβ := D.β_pos
  have hσ := D.σ_sq_pos
  have hp : 2 * (D.β ^ 2 * D.σ_sq) ≠ 0 := by positivity
  rw [linearResponse_entropyRate_eq hβ.ne', linearResponseRateFunction,
    div_eq_zero_iff, or_iff_left hp, sq_eq_zero_iff, sub_eq_zero, one_mul]

/-- The emission scheme with `σ(W) = β·W` and, as `I`, the rate function for the entropy production.
The distributions are zero, as in `linearResponseEmissionScheme`. -/
noncomputable def linearResponseEmissionScheme_σForm
    (D : LDPLinearResponseData) : AnalogHawkingEmissionScheme where
  P_F := WorkDistribution.zero
  P_R := WorkDistribution.zero
  σ := fun W => D.β * W
  satisfies_HDB := by intro W; simp [WorkDistribution.zero]
  I := linearResponseRateFunction_σForm D.β D.σ_sq

/-- The entropy functional `σ(W) = β·W` of the scheme is nonnegative for `W ≥ 0`. -/
theorem linearResponseEmissionScheme_σForm_monotonicityCompatible
    (D : LDPLinearResponseData) :
    monotonicityCompatibleEmission (linearResponseEmissionScheme_σForm D) := by
  intro W hW
  unfold linearResponseEmissionScheme_σForm
  exact mul_nonneg D.β_pos.le hW

/-- The function `I` of the scheme has the Gallavotti-Cohen symmetry for entropy production. -/
theorem linearResponseEmissionScheme_σForm_gcCompatible
    (D : LDPLinearResponseData) :
    gcCompatibleEmission (linearResponseEmissionScheme_σForm D) :=
  linearResponseRateFunction_σForm_satisfies_GC D

/-! ## Summary for the linear-response schemes -/

/-- The facts of this file about linear-response data, in one statement: positivity of the data, the
symmetry for work and for entropy production, and the sign of the entropy functional, for the two
schemes. -/
theorem wave_2c_stage5_ldp_starter_closure
    (D : LDPLinearResponseData) :
    (0 < D.β ∧ 0 < D.σ_sq) ∧
    WFormGallavottiCohen D.β (linearResponseRateFunction D.β D.σ_sq) ∧
    monotonicityCompatibleEmission (linearResponseEmissionScheme D) ∧
    WFormGallavottiCohen D.β (linearResponseEmissionScheme D).I ∧
    GallavottiCohenSymmetry
      (linearResponseRateFunction_σForm D.β D.σ_sq) ∧
    monotonicityCompatibleEmission (linearResponseEmissionScheme_σForm D) ∧
    gcCompatibleEmission (linearResponseEmissionScheme_σForm D) :=
  ⟨⟨D.β_pos, D.σ_sq_pos⟩,
   D.gcCompatible_W_form,
   linearResponseEmissionScheme_monotonicityCompatible D,
   linearResponseEmissionScheme_WFormGC D,
   linearResponseRateFunction_σForm_satisfies_GC D,
   linearResponseEmissionScheme_σForm_monotonicityCompatible D,
   linearResponseEmissionScheme_σForm_gcCompatible D⟩

/-! ## §6. Non-Gaussian rate-function generalization (Session 14, 2026-05-05)

Stage-5+ extension of the linear-response Gaussian LDP starter to
**non-Gaussian rate functions** satisfying the W-form Gallavotti-Cohen
symmetry. Establishes a structural characterization theorem:
`WFormGallavottiCohen β I` iff `I` decomposes as a "linear bias" piece
`-β·W/2` plus an even function `g(W) = g(-W)`.

This theorem decouples the Wave 2c Stage-5 substrate verdict from the
Gaussian assumption — any rate function in the "linear bias + even part"
class satisfies the W-form GC, including non-Gaussian shapes (quartic,
Kramers-style logarithmic, two-state-Markov-chain bimodal, etc.).
The full measure-theoretic LDP machinery for arbitrary
sufficiently-regular non-Gaussian shapes remains a Mathlib upstream-PR
target.

Substantive content:
  1. `nonGaussianRateFunction β g` — generic rate function with linear
     bias `-β·W/2` plus even part `g`.
  2. `nonGaussianRateFunction_satisfies_WFormGC` — sufficient direction.
  3. `WFormGC_iff_linear_bias_plus_even` — full characterization
     biconditional.
  4. Concrete non-Gaussian witness: `quarticRateFunction β k` with
     `g(W) = k·W^4`. -/

/-- **Generic rate function with linear bias + even part.**

For any `β : ℝ` and even function `g : ℝ → ℝ`, the rate function

    I(W) := -β·W/2 + g(W)

satisfies the W-form Gallavotti-Cohen symmetry at β by construction.
The linear-response Gaussian (§2) is the special case
`g(W) := (W² + (β·σ²/2)²) / (2·σ²)`. -/
noncomputable def nonGaussianRateFunction (β : ℝ) (g : ℝ → ℝ) : ℝ → ℝ :=
  fun W => -β * W / 2 + g W

/-- **Any "linear bias + even part" rate function satisfies the W-form GC at β.**

Direct algebraic proof: `I(W) - I(-W) = (-β·W/2 + g(W)) - (β·W/2 + g(-W))
= -β·W + (g(W) - g(-W)) = -β·W + 0 = -β·W` (using `g` even). -/
theorem nonGaussianRateFunction_satisfies_WFormGC
    (β : ℝ) (g : ℝ → ℝ) (h_even : ∀ W, g W = g (-W)) :
    WFormGallavottiCohen β (nonGaussianRateFunction β g) := by
  intro W
  unfold nonGaussianRateFunction
  rw [← h_even W]
  ring

/-- **Characterization theorem: `WFormGallavottiCohen β I` iff `I` admits
the "linear bias + even part" decomposition.**

Substantive structural finding: the W-form GC is *equivalent* to the
existence of the decomposition `I(W) = -β·W/2 + g(W)` with `g` even.
Forward direction: define `g(W) := I(W) + β·W/2` and show it's even
using the GC relation. Backward: §6.2's sufficient direction.

This is the **NON-GAUSSIAN generalization** of the Wave 2c Stage 5 LDP
starter: any rate function in this class satisfies W-form GC, not only
the Gaussian. -/
theorem WFormGC_iff_linear_bias_plus_even (β : ℝ) (I : ℝ → ℝ) :
    WFormGallavottiCohen β I ↔
      ∃ g : ℝ → ℝ, (∀ W, g W = g (-W)) ∧
        (∀ W, I W = -β * W / 2 + g W) := by
  constructor
  · intro hGC
    refine ⟨fun W => I W + β * W / 2, ?_, ?_⟩
    · intro W
      have h := hGC W
      linarith
    · intro W
      ring
  · rintro ⟨g, h_even, h_decomp⟩
    intro W
    rw [h_decomp W, h_decomp (-W), ← h_even W]
    ring

/-- **Concrete non-Gaussian witness: quartic rate function.**

For any `β : ℝ` and `k : ℝ`, the rate function

    I_quartic(W) := -β·W/2 + k·W^4

satisfies the W-form Gallavotti-Cohen symmetry at β. The quartic part
`g(W) = k·W^4` is even, so the §6.2 sufficient condition applies.

Substantive non-Gaussian witness: quartic rate functions arise in BEC
trajectory thermodynamics from anharmonic noise (beyond the Gaussian
linear-response regime). The W-form GC content is preserved despite
the non-Gaussian shape — the substrate-level Crooks ratio is robust
to this generalization. -/
noncomputable def quarticRateFunction (β k : ℝ) : ℝ → ℝ :=
  fun W => -β * W / 2 + k * W ^ 4

theorem quarticRateFunction_satisfies_WFormGC (β k : ℝ) :
    WFormGallavottiCohen β (quarticRateFunction β k) := by
  apply nonGaussianRateFunction_satisfies_WFormGC β (fun W => k * W ^ 4)
  intro W
  ring

/-- **§6 closure summary.**

Bundles the non-Gaussian generalization content into a single closure:
the characterization biconditional, the quartic witness, and recovery
of the Gaussian linear-response form (§2) as a special case. -/
theorem wave_2c_stage5_nonGaussian_closure (β k : ℝ) :
    (∀ I : ℝ → ℝ,
      WFormGallavottiCohen β I ↔
        ∃ g : ℝ → ℝ, (∀ W, g W = g (-W)) ∧
          (∀ W, I W = -β * W / 2 + g W)) ∧
    WFormGallavottiCohen β (quarticRateFunction β k) :=
  ⟨WFormGC_iff_linear_bias_plus_even β,
   quarticRateFunction_satisfies_WFormGC β k⟩

/-! ## §7. Abstract LDP rate function class (Wave 2c.5c+, Session 27)

The class `IsLDPRateFunction` collects two properties: `I 0 = 0` and the W-form
Gallavotti-Cohen symmetry. ⚠️ Despite the name, members are in general NOT rate
functions of large deviation principles. A rate function is nonnegative and
vanishes at the mean, not at `0`; a member that is differentiable at `0` and
nonnegative near `0` has `β = 0`
(`IsLDPRateFunction.beta_eq_zero` in `SKEFTHawking.LDP.FluctuationSymmetry`). The
definition of a rate function is `SKEFTHawking.LDP.HasLDP`. Members include
`quarticRateFunction` (§6) and the centered Gaussian
`linearResponseRateFunctionCentered`, which for `σ² > 0` is a rate function minus
its value at `0`.

**Class fields:**
1. **`zero_at_zero`** — `I(0) = 0`, a normalization of the additive constant.
2. **`wForm_gc`** — W-form Gallavotti-Cohen at β: `I(W) - I(-W) = -β·W`.

It follows (`linear_bias_plus_even`) that `I` decomposes as `-β·W/2 + g(W)` for
some even `g`, which is equivalent to `wForm_gc` by §6's characterization theorem.

**Substantive content:**
- The class is non-vacuously inhabited by both a Gaussian and a non-Gaussian
  function.
- The class predicate is *not* trivially dischargeable (the W-form GC field
  has substantive algebraic content; for the linear-response Gaussian, the
  proof uses `field_simp` + `ring` chains).
- The bridge to `WFormGallavottiCohen` makes `IsLDPRateFunction β I` strictly
  stronger than W-form GC alone (adds `zero_at_zero` regularity).

This class is the *abstract* form of the Wave 2c LDP starter (§§1-5 = concrete
Gaussian; §6 = concrete non-Gaussian). The measure-theoretic principle is in
`SKEFTHawking.LDP.Principle`, and `SKEFTHawking.LDP.FluctuationSymmetry` derives
the symmetry from a fluctuation relation on the measures.
-/

/-- **Normalized Gallavotti-Cohen class.** `IsLDPRateFunction β I` says that `I 0 = 0` and
that `I` satisfies the W-form Gallavotti-Cohen symmetry at `β`. It does not say that `I` is the
rate function of a large deviation principle, and for `β ≠ 0` no member differentiable at `0` is
one (`IsLDPRateFunction.not_exists_rate_eq` in `SKEFTHawking.LDP.FluctuationSymmetry`). -/
class IsLDPRateFunction (β : ℝ) (I : ℝ → ℝ) : Prop where
  /-- Normalization at the no-work event (W = 0). -/
  zero_at_zero : I 0 = 0
  /-- W-form Gallavotti-Cohen symmetry at β. -/
  wForm_gc : WFormGallavottiCohen β I

namespace IsLDPRateFunction

variable {β : ℝ} {I : ℝ → ℝ}

/-- The linear-bias-plus-even decomposition is implied by the class. -/
theorem linear_bias_plus_even (h : IsLDPRateFunction β I) :
    ∃ g : ℝ → ℝ, (∀ W, g W = g (-W)) ∧ (∀ W, I W = -β * W / 2 + g W) :=
  (WFormGC_iff_linear_bias_plus_even β I).mp h.wForm_gc

end IsLDPRateFunction

/-!
**Substantive finding for the §2 linear-response Gaussian.** The §2 form
`linearResponseRateFunction β σ² (W) := (W - β·σ²/2)² / (2·σ²)` does NOT
satisfy `zero_at_zero` — at W = 0, it evaluates to `β²·σ²/8 ≠ 0` (the
FDT-pinned mean shifts the minimum away from W=0). That is as it should be: §2's
form is, for `σ² > 0`, a genuine rate function
(`SKEFTHawking.LDP.hasLDP_linearResponse`), and it vanishes at the mean. `linearResponseRateFunctionCentered` below subtracts
the constant `I(0)` to satisfy `zero_at_zero`; it is negative at the mean when
`β ≠ 0` and `σ² > 0`, so it is then not a rate function. The W-form GC is
preserved under constant shifts.
-/

/-- **Re-centered linear-response rate function.** Subtracts `I(0)` so that
the function vanishes at the no-work event.

Note: the W-form GC is preserved under constant shifts (`I(W) - C - (I(-W) - C)
= I(W) - I(-W)`), so the re-centered form retains the same fluctuation-theorem
content. For `σ² > 0` the genuine rate function is §2's uncentered form, not this one.
-/
noncomputable def linearResponseRateFunctionCentered (β σ_sq : ℝ) : ℝ → ℝ :=
  fun W => linearResponseRateFunction β σ_sq W - linearResponseRateFunction β σ_sq 0

@[simp]
theorem linearResponseRateFunctionCentered_zero (β σ_sq : ℝ) :
    linearResponseRateFunctionCentered β σ_sq 0 = 0 := by
  simp [linearResponseRateFunctionCentered]

theorem linearResponseRateFunctionCentered_satisfies_WFormGC
    (β σ_sq : ℝ) (h : σ_sq ≠ 0) :
    WFormGallavottiCohen β (linearResponseRateFunctionCentered β σ_sq) := by
  intro W
  simp [linearResponseRateFunctionCentered]
  have h_orig := linearResponseRateFunction_satisfies_WFormGC β σ_sq h W
  linarith

instance (β σ_sq : ℝ) [Fact (σ_sq ≠ 0)] :
    IsLDPRateFunction β (linearResponseRateFunctionCentered β σ_sq) where
  zero_at_zero := linearResponseRateFunctionCentered_zero β σ_sq
  wForm_gc := linearResponseRateFunctionCentered_satisfies_WFormGC β σ_sq Fact.out

/-- **Instance: the quartic function belongs to `IsLDPRateFunction`.**

`zero_at_zero` proof: substitution `W = 0` gives `-β·0/2 + k·0^4 = 0`. ✓
`wForm_gc` proof: §6's `quarticRateFunction_satisfies_WFormGC`. -/
instance (β k : ℝ) :
    IsLDPRateFunction β (quarticRateFunction β k) where
  zero_at_zero := by simp [quarticRateFunction]
  wForm_gc := quarticRateFunction_satisfies_WFormGC β k

-- Lean v4.32 turned "instance has arguments that cannot be inferred by TC" from a lint
-- warning into a hard error. `h_even`/`h_zero` are genuine explicit hypotheses of this
-- witness (it is applied by hand, never by synthesis), so the check is disabled here rather
-- than the statement weakened.
-- Lean v4.32 made `checkImpossibleInstance` an unconditional hard error: an `instance` may not
-- carry explicit hypotheses that appear neither in the return type nor in an instance-implicit
-- argument. `h_even`/`h_zero` are exactly that, so this witness could never have been found by
-- synthesis; it is applied by hand below (§7 closure). Demoted to `theorem` — the statement and
-- the call site are unchanged, only the (inoperative) `instance` attribute is dropped.
/-- **Any "linear bias + even part with `g(0) = 0`" function belongs to
`IsLDPRateFunction`.** Generalizes the quartic case; covers
arbitrary even functions `g` with `g(0) = 0` (e.g., `k·W^(2n)` for any n ≥ 1,
`k·(cosh(W) - 1)`, etc.). -/
theorem nonGaussianRateFunction_isLDPRateFunction
    (β : ℝ) (g : ℝ → ℝ) (h_even : ∀ W, g W = g (-W)) (h_zero : g 0 = 0) :
    IsLDPRateFunction β (nonGaussianRateFunction β g) where
  zero_at_zero := by simp [nonGaussianRateFunction, h_zero]
  wForm_gc := nonGaussianRateFunction_satisfies_WFormGC β g h_even

/-- **§7 closure summary.**

The abstract `IsLDPRateFunction` class is non-vacuously inhabited by:
1. The re-centered linear-response Gaussian rate function (§2 generalization).
2. The quartic non-Gaussian rate function (§6).
3. Any "linear bias + even with `g(0)=0`" non-Gaussian rate function.

Membership is an algebraic statement about these functions, not a large deviation
principle: for `β ≠ 0` the first two are rate functions of no family of measures
(`not_exists_rate_eq_centered`, `not_exists_rate_eq_quartic` in
`SKEFTHawking.LDP.FluctuationSymmetry`; the first for `σ² ≠ 0`).

This closure theorem is the substantive Wave 2c.5c+ deliverable: instead of
discharging individual LDP cases ad hoc, downstream consumers get a uniform
typeclass interface, and adding new rate-function families requires only a
new `instance` declaration. -/
theorem wave_2c_5c_abstract_LDP_class_closure
    (β σ_sq k : ℝ) (h : σ_sq ≠ 0) (g : ℝ → ℝ)
    (h_even : ∀ W, g W = g (-W)) (h_zero : g 0 = 0) :
    -- (1) The re-centered linear-response Gaussian is in the class.
    (haveI : Fact (σ_sq ≠ 0) := ⟨h⟩
     IsLDPRateFunction β (linearResponseRateFunctionCentered β σ_sq)) ∧
    -- (2) The quartic function is in the class.
    IsLDPRateFunction β (quarticRateFunction β k) ∧
    -- (3) So is any linear-bias-plus-even function with g(0) = 0.
    IsLDPRateFunction β (nonGaussianRateFunction β g) := by
  refine ⟨?_, ?_, ?_⟩
  · haveI : Fact (σ_sq ≠ 0) := ⟨h⟩
    infer_instance
  · infer_instance
  · exact nonGaussianRateFunction_isLDPRateFunction β g h_even h_zero

end SKEFTHawking.CrooksAnalogHawking
