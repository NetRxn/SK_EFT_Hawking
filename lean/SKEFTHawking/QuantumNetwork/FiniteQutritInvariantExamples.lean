import SKEFTHawking.QuantumNetwork.FiniteQutritInvariantReconstruction

/-!
# System blocks of a joint qutrit and spectator matrix

Fixing the spectator row and column gives a complex-linear map onto system
matrices. Amplified Kraus maps act on each such block by the system map alone.
-/

noncomputable section
namespace SKEFTHawking.QuantumNetwork.FiniteQutritInvariantExamples
open Matrix FiniteInterventionProcess FiniteAdaptiveKrausRealization
open FiniteQutritPhysicalMemory FiniteQutritInvariantCarrier
open FiniteQutritInvariantReconstruction FinitePhysicalMemoryDimension
open scoped BigOperators ComplexOrder Kronecker InnerProductSpace

variable (E : Type*) [Fintype E] [DecidableEq E]

/-- A system block for fixed spectator row and column, complex-linear on all inputs. -/
def block (e f : E) : Matrix (Q × E) (Q × E) ℂ →ₗ[ℂ] Mat where
  toFun X := fun a b => X (a,e) (b,f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem amplified_channel_product {k : ℕ} (K : Fin k → Mat) (X : Mat)
    (σ : Matrix E E ℂ) :
    krausMap (fun k => K k ⊗ₖ (1 : Matrix E E ℂ)) (X ⊗ₖ σ) = krausMap K X ⊗ₖ σ := by
  simp only [krausMap, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  ext ⟨i,e⟩ ⟨j,f⟩
  simp only [Matrix.sum_apply, Matrix.kronecker_apply, Finset.sum_mul]

omit [Fintype E] [DecidableEq E] in
theorem block_apply (e f : E) (X : Matrix (Q × E) (Q × E) ℂ) (a b : Q) :
    block E e f X a b = X (a,e) (b,f) := rfl

theorem amplified_sandwich_block (A : Mat) (X : Matrix (Q × E) (Q × E) ℂ)
    (e f : E) :
    block E e f ((A ⊗ₖ (1 : Matrix E E ℂ)) * X *
      (A ⊗ₖ (1 : Matrix E E ℂ))ᴴ) = A * block E e f X * Aᴴ := by
  ext i j
  simp [block_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_kronecker, Matrix.one_apply]

theorem amplified_kraus_block {k : ℕ} (K : Fin k → Mat)
    (X : Matrix (Q × E) (Q × E) ℂ) (e f : E) :
    block E e f (krausMap (fun k => K k ⊗ₖ (1 : Matrix E E ℂ)) X) =
      krausMap K (block E e f X) := by
  simp only [krausMap, map_sum, amplified_sandwich_block]

end SKEFTHawking.QuantumNetwork.FiniteQutritInvariantExamples
