import SKEFTHawking.PinPlusSemicircle

/-!
# What an ordinary Spin(4) word can observe on the signed meridian

Use one fixed chiral frame. The two endpoint operators factor as actual
Spin(4) links times a single odd Clifford generator. Neither is a product
of the bare Dirac links. Their conjugations agree on every matrix.
This excludes only readouts depending on that conjugation alone.
Choosing an orientation-reversing transition and its sign remains physical input.
-/
namespace SKEFTHawking.PinPlusSymbol.Semicircle
open ADW.FiniteGrassmannCoframe Matrix PinPlusSpinorRestriction PinPlusSpinorTower
noncomputable section

abbrev M4 := Matrix (Fin 4) (Fin 4) ℂ

private def blk := Matrix.reindexAlgEquiv ℂ ℂ diracIndex

theorem even_word (us : List Spin4) :
    Commute gamma5 (us.map dirac).prod := by
  induction us with
  | nil => simp
  | cons u us ih =>
    rw [List.map_cons,List.prod_cons]
    refine Commute.mul_right ?_ ih
    change blk (fromBlocks 1 0 0 (-1)) * blk (fromBlocks u.1.val 0 0 u.2.val) =
      blk (fromBlocks u.1.val 0 0 u.2.val) * blk (fromBlocks 1 0 0 (-1))
    rw [← map_mul, ← map_mul]
    simp [Matrix.fromBlocks_multiply]

def liftBlock : Deck.Sign → M4
  | .positive => gamma5
  | .negative => -gamma5

def lifted (l : Deck.Sign) := liftBlock l * gamma 3

def gluing : Deck.Sign → Spin4
  | .positive => (1,minusIdentitySU2)
  | .negative => specialSpin4

theorem half_link (l : Deck.Sign) : dirac (gluing l) = liftBlock l := by
  cases l
  · rfl
  · change blk (fromBlocks (-1) 0 0 1) = -blk (fromBlocks 1 0 0 (-1))
    rw [← map_neg]
    simp [Matrix.fromBlocks_neg]

private theorem axisThree : gamma 3 = blk (fromBlocks 0 1 1 0) := by
    change blk (fromBlocks 0 (q 3) (q 3)ᴴ 0) = _
    rw [show q 3 = 1 from rfl, Matrix.conjTranspose_one]

private theorem axisThree_square : gamma 3 * gamma 3 = 1 := by
    rw [axisThree,← map_mul]
    simp [fromBlocks_multiply,fromBlocks_one]

theorem lifted_unitary (l : Deck.Sign) : lifted l * (lifted l)ᴴ = 1 := by
  rw [lifted, ← half_link, Matrix.conjTranspose_mul, gamma_hermitian,
    ← Matrix.mul_assoc, Matrix.mul_assoc (dirac _) (gamma 3) (gamma 3),
    axisThree_square,mul_one,dirac_unitary]

theorem odd_block (l : Deck.Sign) :
    lifted l (diracIndex (.inl 0)) (diracIndex (.inr 0)) = (l.firstSign : ℂ) := by
  rw [lifted,axisThree,← half_link]
  change (blk (fromBlocks _ 0 0 _) * blk _) _ _ = _
  rw [← map_mul]
  cases l <;> simp [blk,fromBlocks_multiply,gluing,specialSpin4,minusIdentitySU2,PinPlusSpectralResponse.Lift.firstSign]

theorem word_link (us : List Spin4) : (us.map dirac).prod = dirac us.prod := by
  induction us with
  | nil => simp [dirac_identity]
  | cons u us ih =>
    rw [List.map_cons,List.prod_cons,ih,List.prod_cons]
    change blk (fromBlocks u.1.val 0 0 u.2.val) * blk (fromBlocks us.prod.1.val 0 0 us.prod.2.val) =
      blk (fromBlocks (u.1.val * us.prod.1.val) 0 0 (u.2.val * us.prod.2.val))
    rw [← map_mul]
    simp [fromBlocks_multiply]

theorem no_link (l : Deck.Sign) (us : List Spin4) : (us.map dirac).prod ≠ lifted l := by
  intro he
  have ho := odd_block l
  rw [← he,word_link] at ho
  cases l <;> simp [dirac,PinPlusSpectralResponse.Lift.firstSign] at ho

theorem same_conjugation (X : M4) :
    lifted .positive * X * (lifted .positive)ᴴ = lifted .negative * X * (lifted .negative)ᴴ := by
  simp [lifted,liftBlock]

theorem is_return (l : Deck.Sign) (v : Spinor) :
    returned l 3 v = lifted l *ᵥ v := by
  have ht : gamma 0 * gamma 1 * gamma 2 = gamma5 * gamma 3 := by
    rw [← gamma_order_chirality, Matrix.mul_assoc _ (gamma 3) (gamma 3),axisThree_square,mul_one]
  rw [return_formula,triple,ht]
  cases l <;> simp [PinPlusSpectralResponse.Lift.firstSign,lifted,liftBlock,Matrix.neg_mulVec]

open PinPlusPolynomialSpan PinPlusSpectralResponse

def byConjugation (l : Deck.Sign) (X : M4) := lifted l * X * (lifted l)ᴴ

theorem phase_not_from_conjugation :
    ¬ ∃ readout : (M4 → M4) → ℂ, ∀ l : Deck.Sign,
       readout (byConjugation l) = Complex.exp (-(Real.pi : ℂ) * Complex.I * closedEta l 0 / 2) := by
  rintro ⟨f,h⟩
  have hp (l : Deck.Sign) : f (byConjugation l) = oneFieldPhase l := by
    rw [h,continued_phase l (analytic_closedEta l) (fun _ hs ↦ hasSum_closed l hs),closedPhase_eq]
  have he : byConjugation .positive = byConjugation .negative := funext same_conjugation
  have a := hp .positive
  rw [he,hp] at a
  have bad := (oneFieldPhase_eq_isingPhase_iff .positive).mp
    (a.symm.trans ((oneFieldPhase_eq_isingPhase_iff .negative).mpr rfl))
  cases bad

end
end SKEFTHawking.PinPlusSymbol.Semicircle
