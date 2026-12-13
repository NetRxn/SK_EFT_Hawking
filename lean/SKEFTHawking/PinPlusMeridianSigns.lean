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


/-!
# Relative test in the axis-3 frame

Conjugating by the actual special Spin(4) link exchanges the two return
matrices. A scalar class function of that matrix cannot distinguish the phases.
Transporting the ordered Clifford reference together with the return permits
a normalized relative trace. The reference itself must be supplied. This is
a common frame change at one point, without a physical choice of lift.
-/
def changeFrame (U : Spin4) (A : M4) := dirac U * A * (dirac U)ᴴ

theorem special_flip : changeFrame specialSpin4 (lifted .positive) = lifted .negative := by
  rw [changeFrame,lifted,lifted,← half_link,← half_link,axisThree]
  let d := fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let e := fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 (-1 : Matrix (Fin 2) (Fin 2) ℂ)
  change blk d * (blk e * blk _) * (blk d)ᴴ = blk d * blk _
  have ha : (blk d)ᴴ = blk d := by simp [blk,d, fromBlocks_conjTranspose]
  rw [ha,← map_mul,← map_mul,← map_mul,← map_mul]
  simp [d,e,fromBlocks_multiply]

def relativeTrace (T R : M4) : ℂ := trace (R * Tᴴ) / 4

theorem relative_invariant (U : Spin4) (T R : M4) :
    relativeTrace (changeFrame U T) (changeFrame U R) = relativeTrace T R := by
  have h := dirac_unitary U
  have k := mul_eq_one_comm.mp h
  unfold relativeTrace changeFrame
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    ← mul_assoc, mul_assoc (dirac U * R), k, mul_one, ← mul_assoc,
    trace_mul_comm, ← mul_assoc, ← mul_assoc, k,one_mul]

theorem extract_sign (l : Deck.Sign) :
    relativeTrace (gamma5 * gamma 3) (lifted l) = (l.firstSign : ℂ) := by
  have h := lifted_unitary .positive
  change (gamma5 * gamma 3) * (gamma5 * gamma 3)ᴴ = 1 at h
  rw [conjTranspose_mul] at h
  cases l <;> norm_num [relativeTrace,lifted,liftBlock, Lift.firstSign,h,trace_one]

def meridianPhase (l : Deck.Sign) :=
  Complex.exp (-(Real.pi : ℂ) * Complex.I * closedEta l 0 / 2)

theorem eta_iff (l : Deck.Sign) : meridianPhase l = AnomalyPhase.isingPhase ↔ l = .negative := by
  rw [meridianPhase,continued_phase l (analytic_closedEta l) (fun _ hs ↦ hasSum_closed l hs),
    closedPhase_eq,oneFieldPhase_eq_isingPhase_iff]

theorem no_single_matrix :
    ¬ ∃ f : M4 → ℂ, (∀ U R, f (changeFrame U R) = f R) ∧ ∀ l, f (lifted l) = meridianPhase l := by
  rintro ⟨f,inv,h⟩
  have he := inv specialSpin4 (lifted .positive)
  rw [special_flip,h,h] at he
  have bad := (eta_iff .positive).mp (he.symm.trans ((eta_iff .negative).mpr rfl))
  cases bad

theorem paired_test (U : Spin4) (l : Deck.Sign) :
    meridianPhase l = AnomalyPhase.isingPhase ↔
      relativeTrace (changeFrame U (gamma5 * gamma 3)) (changeFrame U (lifted l)) = -1 := by
  rw [eta_iff,relative_invariant,extract_sign]
  cases l <;> norm_num [Lift.firstSign]
  exact fun h ↦ by cases h

end
end SKEFTHawking.PinPlusSymbol.Semicircle
