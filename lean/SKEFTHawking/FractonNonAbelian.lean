import SKEFTHawking.Basic

/-!
# Non-Abelian Fracton Theories: Recorded Labels

## Overview

This module records a classification and four comparisons between fracton
symmetric tensor gauge theories and Yang-Mills (YM) theory. They are labels,
not derivations: `ym_compatibility` is defined as `false` on each case, the
theorems about it hold by `rfl`, and the four comparisons are inequalities
between declared numbers such as `2 ≠ 1`. They do not prove that a fracton
theory is incompatible with a Yang-Mills algebra.

The theorem is in `GaugeClosure.lean`. The transformations
`δ_α A = D α + ⁅A, α⁆` close with parameters that do not depend on `A` if and
only if `D` is a derivation (`GaugeClosure.closes_iff_derivation`, for a Lie
algebra with a nonzero double bracket). So `∂ᵢ` closes, and in characteristic
zero `δ A_ij = ∂ᵢ∂ⱼ α + ⁅A_ij, α⁆` does not
(`GaugeClosure.symmetricTensor_not_closes`). With at least two variables, over a
field with `2 ≠ 0`, the tensor transformation closes only for an abelian algebra
(`GaugeClosure.symmetricTensor_closes_iff`).

The theorem covers only this transformation, with parameters that do not depend
on A and no other fields. Theories with further fields, field-dependent
parameters or another transformation law are outside it. Whether a given
published theory is of this form is not examined here. The mobility of charges
is a separate matter.

## The Recorded Comparisons

1. **Derivative order**: fracton uses ∂∂ (2 derivatives), YM uses ∂ (1 derivative)
2. **Tensor rank**: the fracton gauge field A_ij is rank-2 symmetric, the YM
   gauge field A_μ is rank-1
3. **Gauge parameter**: one scalar α against dim(G) components. This compares the
   abelian fracton theory with YM; a fracton theory with a colour index has
   dim(G) parameter functions too
4. **Mobility**: isolated fracton charges are immobile, YM charges are mobile

## Recorded Constructions

- Wang-Xu-Yau (WXY): non-Abelian tensor gauge theory
- Bulmash-Barkeshli (BB): twisted fracton models

## References

- Wang-Xu-Yau (2023): non-Abelian tensor gauge theories
- Bulmash-Barkeshli (PRX 2019): generalized gauge theories for fractons
- Pretko (PRB 2017): original fracton gauge theory
- Slagle-Kim (PRB 2017): fracton field theory
-/

namespace SKEFTHawking.FractonNonAbelian

/-!
## Fracton Gauge Types
-/

/-- Classification of fracton gauge theory types by their non-Abelian structure. -/
inductive FractonGaugeType where
  /-- Abelian symmetric tensor gauge theory (Pretko) -/
  | abelian_tensor
  /-- Wang-Xu-Yau non-Abelian tensor gauge theory -/
  | non_abelian_wxy
  /-- Bulmash-Barkeshli twisted fracton model -/
  | non_abelian_bb

/-- Recorded label: whether a fracton gauge type is classified as compatible with a
    Yang-Mills algebra. The value is set to `false` by definition and is not derived.
    For a theorem see `GaugeClosure.closes_iff_derivation` and its scope. -/
def ym_compatibility : FractonGaugeType → Bool
  | FractonGaugeType.abelian_tensor => false
  | FractonGaugeType.non_abelian_wxy => false
  | FractonGaugeType.non_abelian_bb => false

/-- The label of the Wang-Xu-Yau type is `false`, by definition of `ym_compatibility`.
    Nothing about the gauge algebra of that construction is derived here. -/
theorem wxy_not_ym_compatible :
    ym_compatibility FractonGaugeType.non_abelian_wxy = false := rfl

/-- The label of the Bulmash-Barkeshli type is `false`, by definition of
    `ym_compatibility`. Nothing about that construction is derived here. -/
theorem bb_not_ym_compatible :
    ym_compatibility FractonGaugeType.non_abelian_bb = false := rfl

/-- All three labels are `false`, by definition of `ym_compatibility`. This is a record
    of the classification, not a proof of incompatibility. -/
theorem no_fracton_is_ym_compatible (f : FractonGaugeType) :
    ym_compatibility f = false := by
  match f with
  | FractonGaugeType.abelian_tensor => rfl
  | FractonGaugeType.non_abelian_wxy => rfl
  | FractonGaugeType.non_abelian_bb => rfl

/-!
## Recorded Differences

The names below speak of obstructions. What is recorded is a list of four
differences; none of them is shown here to prevent a Yang-Mills algebra.
-/

/-- Names of the 4 recorded differences between fracton and YM theories. -/
inductive Obstruction where
  /-- Fracton uses ∂∂ (2 derivatives), YM uses ∂ (1 derivative) -/
  | derivative_order
  /-- Fracton A_ij is rank-2 symmetric, YM A_μ is rank-1 -/
  | tensor_rank
  /-- Fracton uses scalar α, YM uses Lie-algebra valued Λ^a -/
  | gauge_parameter
  /-- Fracton charges are immobile, YM charges are mobile -/
  | mobility_constraint

/-- The list of the 4 recorded differences. -/
def obstructions : List Obstruction :=
  [Obstruction.derivative_order, Obstruction.tensor_rank,
   Obstruction.gauge_parameter, Obstruction.mobility_constraint]

/-- The declared list has 4 entries. -/
theorem obstruction_count : obstructions.length = 4 := by decide

/-!
## Derivative Order (Comparison 1)

Fracton gauge transformations use 2 spatial derivatives while YM uses 1. The
reason why the order matters is `GaugeClosure.secondOrder_not_closes`; the
comparison of the two declared numbers does not show it.
-/

/-- Derivative order in gauge transformation for different theories. -/
def gauge_derivative_order_fracton : Nat := 2
def gauge_derivative_order_ym : Nat := 1

/-- **Derivative order mismatch:** fracton uses 2, YM uses 1. -/
theorem derivative_order_mismatch :
    gauge_derivative_order_fracton ≠ gauge_derivative_order_ym := by decide

/-- Fracton uses strictly more derivatives than YM. -/
theorem fracton_higher_derivative :
    gauge_derivative_order_fracton > gauge_derivative_order_ym := by decide

/-!
## Tensor Rank (Comparison 2)
-/

/-- Rank of the gauge field for different theories. -/
def gauge_field_rank_fracton : Nat := 2
def gauge_field_rank_ym : Nat := 1

/-- **Tensor rank mismatch:** fracton A_ij is rank 2, YM A_μ is rank 1. -/
theorem tensor_rank_mismatch :
    gauge_field_rank_fracton ≠ gauge_field_rank_ym := by decide

/-!
## Gauge Parameter Dimension (Comparison 3)

The number 1 belongs to the abelian fracton theory. With a colour index the
fracton transformation has dim(G) parameter functions, as in YM.
-/

/-- Dimension of the gauge parameter space. -/
def gauge_param_dim_fracton : Nat := 1      -- scalar α
def gauge_param_dim_ym (N : Nat) : Nat := N * N - 1  -- dim of SU(N) Lie algebra

/-- For SU(2): gauge parameter has 3 components. -/
theorem ym_param_dim_su2 : gauge_param_dim_ym 2 = 3 := by decide

/-- For SU(3): gauge parameter has 8 components. -/
theorem ym_param_dim_su3 : gauge_param_dim_ym 3 = 8 := by decide

/-- **Gauge parameter mismatch for SU(2):** fracton has 1, YM has 3. -/
theorem gauge_param_mismatch_su2 :
    gauge_param_dim_fracton ≠ gauge_param_dim_ym 2 := by decide

/-- **Gauge parameter mismatch for SU(3):** fracton has 1, YM has 8. -/
theorem gauge_param_mismatch_su3 :
    gauge_param_dim_fracton ≠ gauge_param_dim_ym 3 := by decide

/-!
## Summary of the Comparisons
-/

/-- The comparisons of the declared derivative orders, tensor ranks and parameter
    dimensions (for SU(2) and SU(3)), collected. Mobility is not among them. -/
theorem all_obstructions_hold :
    gauge_derivative_order_fracton ≠ gauge_derivative_order_ym ∧
    gauge_field_rank_fracton ≠ gauge_field_rank_ym ∧
    gauge_param_dim_fracton ≠ gauge_param_dim_ym 2 ∧
    gauge_param_dim_fracton ≠ gauge_param_dim_ym 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-!
## Three of the Comparisons
-/

/-- Three inequalities between declared numbers: derivative order, tensor rank and
    parameter dimension for SU(2). In spite of the name, neither independence nor
    sufficiency for incompatibility is stated or proved. -/
theorem obstructions_individually_sufficient :
    -- Declared derivative orders differ
    (gauge_derivative_order_fracton ≠ gauge_derivative_order_ym) ∧
    -- Declared ranks differ
    (gauge_field_rank_fracton ≠ gauge_field_rank_ym) ∧
    -- Declared parameter dimensions differ (for SU(2))
    (gauge_param_dim_fracton ≠ gauge_param_dim_ym 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **The parameter dimension gap grows with N for SU(N).**
    Fracton has 1 scalar parameter; SU(N) has N^2-1 parameters.
    The gap N^2-2 grows quadratically. -/
-- PROVIDED SOLUTION: gauge_param_dim_ym N = N^2 - 1.
-- gauge_param_dim_fracton = 1. Gap = N^2 - 2.
-- For N=2: gap=2. N=3: gap=7. N=4: gap=14.
theorem param_gap_grows :
    gauge_param_dim_ym 3 > gauge_param_dim_ym 2 ∧
    gauge_param_dim_ym 4 > gauge_param_dim_ym 3 := by
  constructor <;> decide

end SKEFTHawking.FractonNonAbelian
