import SKEFTHawking.QuantumNetwork.FiniteAdaptiveKrausRealization

/-!
# Five binary projective settings on a retained qutrit

`wordTree` uses the existing finite intervention process. Both continuations are
retained at every node, including impossible histories. `wordProduct` records
chronological Kraus multiplication, and is proved equal to the actual tree run
on every complex joint input, including correlated spectator inputs.
-/

noncomputable section
namespace SKEFTHawking.QuantumNetwork.FiniteQutritPhysicalMemory
open Matrix FiniteInterventionProcess FiniteAdaptiveKrausRealization
open scoped BigOperators ComplexOrder Kronecker InnerProductSpace

/-- A physical binary projective instrument, with one Kraus operator per outcome. -/
def projectiveReadout {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ)
    (hP : P.IsHermitian) (hPP : P * P = P) : FiniteInstrument ι 2 where
  count := 1
  operators a _ := if a = 0 then P else 1 - P
  normalized := by
    simp only [Fin.sum_univ_two, Fin.sum_univ_one]
    norm_num only [show (1 : Fin 2) ≠ 0 by decide, ite_false, ite_true]
    rw [hP.eq, (Matrix.isHermitian_one.sub hP).eq]
    have hc : (1 - P) * (1 - P) = 1 - P := by
      rw [sub_mul, one_mul, mul_sub, mul_one, hPP, sub_self, sub_zero]
    rw [hPP, hc]
    abel

abbrev Q := Fin 3

abbrev Setting := Fin 5

abbrev Mat := Matrix Q Q ℂ

def projector : Setting → Mat := ![
  !![1,0,0; 0,0,0; 0,0,0],
  !![0,0,0; 0,1,0; 0,0,0],
  !![0,0,0; 0,0,0; 0,0,1],
  !![1/2,1/2,0; 1/2,1/2,0; 0,0,0],
  !![1/2,0,1/2; 0,0,0; 1/2,0,1/2]]

theorem projector_hermitian (j : Setting) : (projector j).IsHermitian := by
  fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [projector, Matrix.conjTranspose_apply]

theorem projector_idempotent (j : Setting) : projector j * projector j = projector j := by
  fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [projector, Matrix.mul_apply, Fin.sum_univ_succ]

theorem projector_trace (j : Setting) : (projector j).trace = 1 := by
  fin_cases j <;> norm_num [projector, Matrix.trace, Fin.sum_univ_succ]

def readout (j : Setting) : FiniteInstrument Q 2 :=
  projectiveReadout (projector j) (projector_hermitian j) (projector_idempotent j)

def outcomeOperator (j : Setting) (a : Fin 2) : Mat :=
  if a = 0 then projector j else 1 - projector j

theorem outcomeOperator_hermitian (j : Setting) (a : Fin 2) :
    (outcomeOperator j a)ᴴ = outcomeOperator j a := by
  unfold outcomeOperator
  split_ifs
  · exact (projector_hermitian j).eq
  · exact (Matrix.isHermitian_one.sub (projector_hermitian j)).eq

variable (E : Type*) [Fintype E] [DecidableEq E]

def liftedOperator (j : Setting) (a : Fin 2) : Matrix (Q × E) (Q × E) ℂ :=
  outcomeOperator j a ⊗ₖ (1 : Matrix E E ℂ)

theorem local_branch (j : Setting) (a : Fin 2) (X : Matrix (Q × E) (Q × E) ℂ) :
    (localStep Q E 2 (readout j)).branch Q E 2 a X =
      liftedOperator E j a * X * (liftedOperator E j a)ᴴ := by
  rw [localStep_branch]
  change krausMap (fun _ : Fin 1 => liftedOperator E j a) X = _
  exact krausMap_singleton _ _

def wordTree : (w : List Setting) → Tree Q E 2 w.length
  | [] => .done
  | j :: w => .node (localStep Q E 2 (readout j)) (fun _ => wordTree w)

def wordProduct : (w : List Setting) → History 2 w.length → Matrix (Q × E) (Q × E) ℂ
  | [], _ => 1
  | j :: w, (a,h) => wordProduct w h * liftedOperator E j a

/-- Later operators act on the left, for all inputs, without terminal normalization. -/
theorem word_run (w : List Setting) (h : History 2 w.length)
    (X : Matrix (Q × E) (Q × E) ℂ) :
    run Q E 2 (wordTree E w) h X = wordProduct E w h * X * (wordProduct E w h)ᴴ := by
  induction w generalizing X with
  | nil => simp [wordTree, wordProduct, run]
  | cons j w ih =>
    rcases h with ⟨a,h⟩
    change run Q E 2 (wordTree E w) h ((localStep Q E 2 (readout j)).branch Q E 2 a X) = _
    rw [ih, local_branch, wordProduct, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

def systemProduct : (w : List Setting) → History 2 w.length → Mat
  | [], _ => 1
  | j :: w, (a,h) => systemProduct w h * outcomeOperator j a

theorem wordProduct_lift (w : List Setting) (h : History 2 w.length) :
    wordProduct E w h = systemProduct w h ⊗ₖ (1 : Matrix E E ℂ) := by
  induction w with
  | nil => simp [wordProduct, systemProduct]
  | cons j w ih =>
    rcases h with ⟨a,h⟩
    simp only [wordProduct, systemProduct, ih, liftedOperator,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- Product inputs preserve their spectator. -/
theorem word_product_input (w : List Setting) (h : History 2 w.length)
    (X : Mat) (σ : Matrix E E ℂ) :
    run Q E 2 (wordTree E w) h (X ⊗ₖ σ) =
      (systemProduct w h * X * (systemProduct w h)ᴴ) ⊗ₖ σ := by
  rw [word_run, wordProduct_lift]
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- Scaled Euclidean coordinates give the weighted Hilbert-Schmidt structure;
the ordinary matrix sup norm plays no role. -/
def operatorEmbedding : Mat →ₗ[ℂ] EuclideanSpace ℂ (Q × Q) where
  toFun X := WithLp.toLp 2 (fun ab => (Real.sqrt 3 : ℂ)⁻¹ * X ab.1 ab.2)
  map_add' X Y := by ext ab; exact mul_add _ _ _
  map_smul' c X := by ext ab; change _ * (c * _) = c * (_ * _); ring

theorem operatorEmbedding_inner (X Y : Mat) :
    ⟪operatorEmbedding X, operatorEmbedding Y⟫_ℂ = (Xᴴ * Y).trace / 3 := by
  have hs : (Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)⁻¹ = 1 / 3 := by
    rw [← mul_inv]
    have h : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    rw [h]
    norm_num
  have hstar : star ((Real.sqrt 3 : ℂ)⁻¹) = (Real.sqrt 3 : ℂ)⁻¹ := by simp
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ ab : Q × Q, ((Real.sqrt 3 : ℂ)⁻¹ * Y ab.1 ab.2) *
    star ((Real.sqrt 3 : ℂ)⁻¹ * X ab.1 ab.2)) = _
  simp only [star_mul, hstar]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  calc
    _ = ((Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)⁻¹) * (star (X b a) * Y b a) := by ring
    _ = _ := by rw [hs]; ring

def rho : Mat := (1 / 3 : ℝ) • 1

theorem rho_density : IsDensityOperator rho := by
  constructor
  · have h : (1 : Mat).PosSemidef := by
      simpa using Matrix.posSemidef_conjTranspose_mul_self (1 : Mat)
    exact h.smul (by norm_num : (0 : ℝ) ≤ 1 / 3)
  · norm_num [rho, Matrix.trace, Fin.sum_univ_succ]

theorem outcomeOperator_idempotent (j : Setting) (a : Fin 2) :
    outcomeOperator j a * outcomeOperator j a = outcomeOperator j a := by
  unfold outcomeOperator
  split_ifs
  · exact projector_idempotent j
  · rw [sub_mul, one_mul, mul_sub, mul_one, projector_idempotent, sub_self, sub_zero]

end SKEFTHawking.QuantumNetwork.FiniteQutritPhysicalMemory
