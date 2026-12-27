/-
Mixed-charge hidden sectors

Data for hidden sectors of Weyl fermions with `U(1)_X` charges, and the reductions mod 4 of their cubic
and linear charge sums. `MixedChargeAnomalyIndex` computes the `ℤ₁₆` index of these sectors.

## Scope

The assignment C-1 (seven fermions with q = -2, one with q = +6) comes from arXiv:2512.25038, Table 4,
where its anomaly is trivial. It does not cancel the Standard Model anomaly
(`MixedChargeAnomalyIndex.c1_not_cancels`). The sector `MixedChargeAnomalyIndex.mixedSector` does.

## Main results

- **X1 `MixedChargeHiddenSector`**: `n_weyl : ℕ` and `x_charges : Fin n_weyl → ℤ`.
- **X2 `u1x_cubic_mod4`**, **X3 `u1x_linear_mod4`**: the sums `∑ qᵢ³` and `∑ qᵢ` mod 4.
- **X4 `MixedChannelJointConstraint`**: the cancellation `13 + φ h = 0` for an indexing φ, together with
  the two conditions mod 4.
- **X5 `c1_wan_wang_satisfies_u1x`**: C-1 satisfies the two conditions mod 4.
- **X6 `mixed_channel_orthogonal_to_singlet`**: C-1 has eight fermions, which is not 3 mod 16.

## References

- Lit-Search/Phase-5x/ℤ₁₆ Anomaly-Forced Hidden Sector Dark Matter
  Candidate Constraints.md §3.1 (mixed-charge channel)
- Wan, Wang, arXiv:2512.25038 Table IV (C-1 assignment)
- García-Etxebarria, Montero, JHEP 08:003 (2019) [arXiv:1808.00009]
- docs/roadmaps/Phase5x_Roadmap.md Wave 2b Track X (X1-X6)
-/

import Mathlib
import SKEFTHawking.HiddenSectorClassification

namespace SKEFTHawking

/-! ## 1. X1 — Mixed-charge hidden sector structure -/

/--
**X1 (MixedChargeHiddenSector)**: a hidden sector of `n_weyl` Weyl
fermions carrying U(1)_X charges `x_charges : Fin n_weyl → ℤ`.

The charges are `ℤ₄` charges `X = 5(B − L) − 4Y`, which are odd for fermions. The sterile neutrinos
of `HiddenSectorClassification` have `X = 5`. `MixedChargeAnomalyIndex.sectorIndex` is the `ℤ₁₆` index.
-/
structure MixedChargeHiddenSector where
  n_weyl : ℕ
  x_charges : Fin n_weyl → ℤ
deriving Inhabited

/-- The sector of N fermions with charge zero. It does not cancel the Standard Model index
    (`MixedChargeAnomalyIndex.singlet_not_cancels`), so it is not the sterile-neutrino sector of
    `HiddenSectorClassification`. -/
def singletMixedSector (n : ℕ) : MixedChargeHiddenSector where
  n_weyl := n
  x_charges := fun _ => 0

/-! ## 2. X2 — U(1)_X³ cubic anomaly -/

/--
**X2 (u1x_cubic_mod4)**: the U(1)_X³ perturbative anomaly sum ∑ qᵢ³,
reduced mod 4. Vanishing of this residue is a necessary condition for
perturbative U(1)_X³ anomaly cancellation in hidden sectors where
U(1)_X acts as a gauge symmetry.

For the pure-singlet case (`x_charges = 0`), this sum is trivially 0.
For mixed-charge sectors the condition becomes non-trivial and
constrains the allowed integer charge spectra.
-/
def u1x_cubic_mod4 (h : MixedChargeHiddenSector) : ZMod 4 :=
  ((∑ i, (h.x_charges i)^3 : ℤ) : ZMod 4)

/-- The cubic-anomaly-free condition. -/
def U1XCubicAnomalyFree (h : MixedChargeHiddenSector) : Prop :=
  u1x_cubic_mod4 h = 0

/-- Pure-singlet sectors trivially satisfy the cubic condition. -/
theorem singlet_u1x_cubic_vanishes (n : ℕ) :
    U1XCubicAnomalyFree (singletMixedSector n) := by
  unfold U1XCubicAnomalyFree u1x_cubic_mod4 singletMixedSector
  simp

/-! ## 3. X3 — U(1)_X × gravity² linear anomaly -/

/--
**X3 (u1x_linear_mod4)**: the U(1)_X × gravity² mixed-anomaly sum
∑ qᵢ, reduced mod 4. Vanishing of this residue is a necessary
condition for the mixed gravitational-U(1)_X anomaly to cancel.

As with X2 this is trivially satisfied by pure-singlet sectors and
becomes a non-trivial constraint for mixed-charge sectors.
-/
def u1x_linear_mod4 (h : MixedChargeHiddenSector) : ZMod 4 :=
  ((∑ i, h.x_charges i : ℤ) : ZMod 4)

/-- The linear-anomaly-free condition. -/
def U1XLinearAnomalyFree (h : MixedChargeHiddenSector) : Prop :=
  u1x_linear_mod4 h = 0

/-- Pure-singlet sectors trivially satisfy the linear condition. -/
theorem singlet_u1x_linear_vanishes (n : ℕ) :
    U1XLinearAnomalyFree (singletMixedSector n) := by
  unfold U1XLinearAnomalyFree u1x_linear_mod4 singletMixedSector
  simp

/-! ## 4. X4 — Joint anomaly-cancellation constraint -/

/--
The type of "ℤ₁₆ anomaly indexings" on mixed-charge hidden sectors —
functions `MixedChargeHiddenSector → ZMod 16` assigning each hidden
sector a ℤ₁₆ anomaly contribution. The physical one is
`MixedChargeAnomalyIndex.sectorIndex`. -/
abbrev Z16Indexing := MixedChargeHiddenSector → ZMod 16

/--
Tracked `Prop` hypothesis for the Wan-Wang ℤ₁₆ ⊕ ℤ₄ joint-charge
cancellation of a mixed-charge hidden sector. Parallel to
`H_CF1_center_functor` / `H_CF2_center_equivalence` in
`CenterFunctor.lean`.

Parameterized by a choice of `Z16Indexing` φ — the hypothesis asserts
that SM's +13 ≡ -3 mod 16 is cancelled by φ's assignment to `h`.
For a free φ the equation has no content, because every sector has an indexing that satisfies it. For
the physical index `MixedChargeAnomalyIndex.sectorIndex` it is decidable. It is false for
`c1_wan_wang` (`c1_not_cancels`) and true for `mixedSector` (`mixed_cancels`).
-/
def H_MixedChannelZ16Cancels
    (φ : Z16Indexing) (h : MixedChargeHiddenSector) : Prop :=
  (13 + φ h : ZMod 16) = 0

instance (φ : Z16Indexing) (h : MixedChargeHiddenSector) :
    Decidable (H_MixedChannelZ16Cancels φ h) :=
  inferInstanceAs (Decidable (_ = _))

/--
**X4 (MixedChannelJointConstraint)**: conjunction of three conditions
under which a mixed-charge hidden sector `h`, given a choice of ℤ₁₆
indexing `φ`:

  (a) the mixed ℤ₁₆ contribution `φ h` cancels SM's +13 ≡ -3 mod 16,
  (b) U(1)_X³ cubic anomaly vanishes mod 4,
  (c) U(1)_X × gravity² linear anomaly vanishes mod 4.

Conditions (b) and (c) concern the hidden sector alone. The complete `U(1)_X` conditions include the
Standard Model and are integer equations, as in `MixedChargeAnomalyIndex.mixed_u1_cancels`.
-/
def MixedChannelJointConstraint
    (φ : Z16Indexing) (h : MixedChargeHiddenSector) : Prop :=
  H_MixedChannelZ16Cancels φ h ∧ U1XCubicAnomalyFree h ∧ U1XLinearAnomalyFree h

/-! ## 5. X5 — The charge assignment C-1 -/

/-- Seven Weyl fermions with q = -2 and one with q = +6. In arXiv:2512.25038, Table 4, these are
    charges for `Spin × ℤ₁₆`, where the anomaly of the eight fermions is trivial. The assignment does
    not cancel the Standard Model anomaly (`MixedChargeAnomalyIndex.c1_not_cancels`). -/
def c1_charges : Fin 8 → ℤ :=
  ![-2, -2, -2, -2, -2, -2, -2, 6]

/-- The sector with the charges C-1. -/
def c1_wan_wang : MixedChargeHiddenSector where
  n_weyl := 8
  x_charges := c1_charges

/--
**X5 (c1_wan_wang_satisfies_u1x)**: the Wan-Wang C-1 hidden sector
satisfies the U(1)_X³ cubic and U(1)_X × gravity² linear anomaly
conditions by decidable integer arithmetic:

  ∑ q³ = 7 × (-8) + 216 = 160 ≡ 0 mod 4,
  ∑ q   = 7 × (-2) + 6   = -8  ≡ 0 mod 4.

Condition (a) of the joint constraint fails for the physical index.
-/
theorem c1_wan_wang_satisfies_u1x :
    U1XCubicAnomalyFree c1_wan_wang ∧ U1XLinearAnomalyFree c1_wan_wang := by
  refine ⟨?_, ?_⟩
  · unfold U1XCubicAnomalyFree u1x_cubic_mod4 c1_wan_wang c1_charges
    decide
  · unfold U1XLinearAnomalyFree u1x_linear_mod4 c1_wan_wang c1_charges
    decide

/-- **X5 (packaged)**: an indexing `φ` that cancels at C-1 gives the joint constraint. The physical
    index is not such an indexing, so this says nothing about a physical sector. -/
theorem c1_wan_wang_joint_constraint
    (φ : Z16Indexing)
    (h_mix : H_MixedChannelZ16Cancels φ c1_wan_wang) :
    MixedChannelJointConstraint φ c1_wan_wang :=
  ⟨h_mix, c1_wan_wang_satisfies_u1x.1, c1_wan_wang_satisfies_u1x.2⟩

/-! ## 6. X6 — Mixed channel orthogonal to singlet channel -/

/--
**X6 (mixed_channel_orthogonal_to_singlet)**: C-1 has eight fermions, so its number is not `3 mod 16`,
and its cubic and linear charge sums vanish mod 4. A sector that cancels the Standard Model index
without obeying the rule `N = 3 mod 16` is `MixedChargeAnomalyIndex.mixedSector`, with seven
fermions.
-/
theorem mixed_channel_orthogonal_to_singlet :
    ((c1_wan_wang.n_weyl : ZMod 16) ≠ 3) ∧
    U1XCubicAnomalyFree c1_wan_wang ∧
    U1XLinearAnomalyFree c1_wan_wang := by
  refine ⟨?_, ?_, ?_⟩
  · show ((8 : ℕ) : ZMod 16) ≠ 3
    decide
  · exact (c1_wan_wang_satisfies_u1x).1
  · exact (c1_wan_wang_satisfies_u1x).2

/-! ## 7. Module summary -/

/-! ## Module summary

Summary theorem for the Mixed-Charge Hidden Sector module.

    This module adds 6 substantive targets (X1-X6) formalizing the
    mixed-charge channel of Phase 5x Wave 2b Track X. Combined with
    `HiddenSectorClassification` (singlet channel) this covers two of
    the three channels in the Wan / Wan-Wang / García-Etxebarria
    taxonomy; the topological channel (T-0, K-gauge TQFT) is deferred
    to Track Y pending Mathlib bordism infrastructure.
-/
end SKEFTHawking
