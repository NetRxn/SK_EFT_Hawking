import SKEFTHawking.FaultTolerance.CircuitFaultDistance

namespace SKEFTHawking.FaultTolerance.CircuitFaultDistance
namespace BackwardSensitivity

/-- The output contribution from one input flip in a packed sensitivity column. -/
def select (live : Bool) (column : Nat) : Nat :=
  if live then column else 0

private theorem select_testBit (live : Bool) (column bit : Nat) :
    (select live column).testBit bit = (live && column.testBit bit) := by
  cases live <;> simp [select]

private theorem cx_adjoint_boolean :
    ∀ xc xt zc zt scx stx scz stz : Bool,
      ((((xc && scx) ^^ ((xt ^^ xc) && stx)) ^^ ((zc ^^ zt) && scz)) ^^ (zt && stz)) =
        ((((xc && (scx ^^ stx)) ^^ (xt && stx)) ^^ (zc && scz)) ^^ (zt && (stz ^^ scz))) := by
  decide +kernel

/-- Transpose one ordered CNOT update through every packed detector and observable output. -/
theorem cx_adjoint (xc xt zc zt : Bool) (scx stx scz stz : Nat) :
    ((select xc scx ^^^ select (xt ^^ xc) stx) ^^^ select (zc ^^ zt) scz) ^^^ select zt stz =
      ((select xc (scx ^^^ stx) ^^^ select xt stx) ^^^ select zc scz) ^^^ select zt (stz ^^^ scz) := by
  apply Nat.eq_of_testBit_eq
  intro bit
  simp only [Nat.testBit_xor, select_testBit]
  exact cx_adjoint_boolean _ _ _ _ _ _ _ _

/-- A measurement record adds its sensitivity to the relevant frame bit.
The local readout fault has the record's standalone output effect. -/
theorem measurement_adjoint (pauliFlip readoutFlip : Bool) (frame record : Nat) :
    select pauliFlip frame ^^^ select (pauliFlip ^^ readoutFlip) record =
      select pauliFlip (frame ^^^ record) ^^^ select readoutFlip record := by
  cases pauliFlip <;> cases readoutFlip <;>
    simp [select, Nat.xor_assoc]

private theorem two_input_impulses_boolean :
    ∀ a b x y left right : Bool,
      (((a ^^ x) && left) ^^ ((b ^^ y) && right)) =
        (((a && left) ^^ (b && right)) ^^ ((x && left) ^^ (y && right))) := by
  decide +kernel

/-- Depolarizing a group adds the joint XOR effect to the chosen source alternative. -/
theorem two_input_impulses (a b x y : Bool) (left right : Nat) :
    select (a ^^ x) left ^^^ select (b ^^ y) right =
      (select a left ^^^ select b right) ^^^ (select x left ^^^ select y right) := by
  apply Nat.eq_of_testBit_eq
  intro bit
  simp only [Nat.testBit_xor, select_testBit]
  exact two_input_impulses_boolean _ _ _ _ _ _

#print axioms cx_adjoint
#print axioms measurement_adjoint
#print axioms two_input_impulses

end BackwardSensitivity
end SKEFTHawking.FaultTolerance.CircuitFaultDistance
