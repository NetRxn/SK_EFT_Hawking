import SKEFTHawking.BHEntropyMicroscopic
import SKEFTHawking.SymTFTAudit.WittClass
import Mathlib

/-!
# A stronger requirement on the horizon central charge

The requirements on `c₋` in this file are separate from `H_HorizonBoundaryCondition`, in which `c₋`
does not enter.

`HorizonModularData.anomalyMatch` is `chiralAnomalyVanishesMod8 c₋`
(`8 ∣ c₋`, the vanishing of the *perturbative* gravitational anomaly mod 8). For the ADW horizon
(`c₋ = 8 N_f`, Wave 8 `adw_chiral_charge_vanishes_mod8`) that condition is **trivially satisfied
for every `N_f`** (`8 ∣ 8 N_f` always) — see `horizon_wave8_anomalyMatch_always`. So as a constraint
on the ADW model it is vacuous.

This module states the stronger requirement `24 ∣ c₋`, written `WittTrivial c₋`
(`SymTFTAudit.WittClass`). It is the framing-anomaly requirement of modular invariance.

- `horizon_wittTrivial_iff_three_generations` — `WittTrivial (8 N_f)`, which is `24 ∣ 8 N_f`, holds **iff `3 ∣ N_f`**
  (UNCONDITIONAL; `SymTFTAudit.chiralCentralCharge_wittTrivial_iff_three_dvd_N_f`).
- `wittTrivial_implies_mod8` — `24 ∣ c ⟹ 8 ∣ c`: `anomalyMatch` follows from the stronger
  requirement.
- `horizon_anomalyMatch_strictly_weaker_than_witt` — `N_f = 1` meets `8 ∣ c₋` and not
  `24 ∣ c₋`, so the stronger requirement does constrain `N_f`.
- `horizon_three_generations_wittTrivial` — witness: three generations meet the stronger requirement.

**What `WittTrivial` does not mean.** `WittTrivial c` is `24 ∣ c`. It is not triviality in the Witt group
of modular categories, which Davydov, Müger, Nikshych and Ostrik relate to a Lagrangian algebra.
Neither implies the other. The trivial category with `c = 8` (E₈ at level 1) is trivial in that group
and `24 ∤ 8`. The product SU(5)₁ ⊠ SO(8)₁ ⊠ (E₈)₁² has `c = 24` and `D² = 20`, which is not a square, so it
has no Lagrangian algebra. These two examples are not formalized here.

Kernel-pure; no new axioms. `c₋ = 8 N_f` here is the ADW horizon charge of Wave 8.
-/

namespace SKEFTHawking
namespace HorizonWittBoundary

open SKEFTHawking.SymTFTAudit SKEFTHawking.BHEntropyMicroscopic

/-- Horizon chiral central charge for `N_f` ADW Dirac species: `c₋ = 8 N_f`
(Wave 8 `adw_chiral_charge_vanishes_mod8`). -/
def horizonChiralCentralCharge (N_f : ℕ) : ℤ := 8 * (N_f : ℤ)

/-- **The sharp requirement on `c₋` ⟺ three-generation divisibility (unconditional).** The horizon's
chiral central charge `c₋ = 8 N_f` is Witt-trivial (in the trivial `ℤ/24` Witt class, i.e.
`24 ∣ c₋`) **iff `3 ∣ N_f`**. Wires `SymTFTAudit.chiralCentralCharge_wittTrivial_iff_three_dvd_N_f`
to the horizon central charge — the sharp form of Wave 8's `anomalyMatch`. -/
theorem horizon_wittTrivial_iff_three_generations (N_f : ℕ) :
    WittTrivial (horizonChiralCentralCharge N_f) ↔ 3 ∣ N_f :=
  chiralCentralCharge_wittTrivial_iff_three_dvd_N_f N_f

/-- **The sharp Witt condition implies Wave 8's mod-8 `anomalyMatch`** (`24 ∣ c ⟹ 8 ∣ c`): the
perturbative `8 ∣ c₋` is exactly the necessary shadow of the sharp Witt-class condition. -/
theorem wittTrivial_implies_mod8 (c : ℤ) (h : WittTrivial c) : (8 : ℤ) ∣ c := by
  rw [WittTrivial_iff_dvd] at h
  exact dvd_trans (by norm_num) h

/-- **Wave 8's `anomalyMatch` is vacuous for the ADW horizon.** `chiralAnomalyVanishesMod8 (8 N_f)`
holds for every `N_f` (witness `k = N_f`), so the mod-8 requirement never constrains the ADW model — the
motivation for the sharp Witt strengthening. -/
theorem horizon_wave8_anomalyMatch_always (N_f : ℕ) :
    chiralAnomalyVanishesMod8 (8 * (N_f : ℝ)) :=
  ⟨(N_f : ℤ), by push_cast; ring⟩

/-- **De-vacuization: the sharp Witt condition is strictly stronger than Wave 8's mod-8 requirement.**
`N_f = 1` PASSES `chiralAnomalyVanishesMod8` but FAILS Witt-triviality (`24 ∤ 8`) — the
strengthening genuinely constrains beyond the perturbative mod-8 anomaly. -/
theorem horizon_anomalyMatch_strictly_weaker_than_witt :
    chiralAnomalyVanishesMod8 (8 * (1 : ℝ)) ∧ ¬ WittTrivial (horizonChiralCentralCharge 1) := by
  refine ⟨⟨1, by norm_num⟩, ?_⟩
  unfold horizonChiralCentralCharge
  rw [WittTrivial_iff_dvd]
  omega

/-- **Witness: three generations satisfy the sharp Witt condition** (`24 ∣ 24`). -/
theorem horizon_three_generations_wittTrivial :
    WittTrivial (horizonChiralCentralCharge 3) := by
  unfold horizonChiralCentralCharge
  rw [WittTrivial_iff_dvd]
  omega

end HorizonWittBoundary
end SKEFTHawking
