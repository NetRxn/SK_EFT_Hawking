import SKEFTHawking.QuantumNetwork.FiniteQutritInvariantExamples

/-!
# Uniformly discarded original setting and outcome

The Kraus alternatives carry both the independent uniform setting and its
binary outcome. Discarding all ten records gives the actual averaged map.
-/

noncomputable section
namespace SKEFTHawking.QuantumNetwork.FiniteQutritAveragedTransfer
open Matrix FiniteInterventionProcess FiniteAdaptiveKrausRealization
open FiniteQutritPhysicalMemory FiniteQutritInvariantCarrier
open FiniteQutritInvariantReconstruction
open scoped BigOperators ComplexOrder Kronecker InnerProductSpace

/-- Discard the original binary outcome at a fixed setting. -/
def pinching (j : Setting) : Mat →ₗ[ℂ] Mat := systemBranch j 0 + systemBranch j 1

/-- The actual uniform setting average, complex-linear on every matrix. -/
def transfer : Mat →ₗ[ℂ] Mat := (1/5 : ℂ) • ∑ j : Setting, pinching j

theorem pinching_apply (j : Setting) (X : Mat) :
    pinching j X = projector j * X * projector j +
      (1-projector j) * X * (1-projector j) := by
  simp [pinching, systemBranch, outcomeOperator]

theorem transfer_apply (X : Mat) :
    transfer X = (1/5 : ℂ) • ∑ j : Setting, pinching j X := by
  simp [transfer, LinearMap.sum_apply]

def amplitude : ℂ := (Real.sqrt 5 : ℂ)⁻¹

theorem amplitude_real : star amplitude = amplitude := by simp [amplitude]

theorem amplitude_square : amplitude * amplitude = 1/5 := by
  have hs : (Real.sqrt 5 : ℂ) * (Real.sqrt 5 : ℂ) = 5 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 5)
  unfold amplitude
  rw [← mul_inv, hs]
  norm_num

/-- The record is the ordered pair (fresh setting, original outcome). -/
def krausOperator (k : Fin 10) : Mat :=
  amplitude • outcomeOperator ((finProdFinEquiv (m := 5) (n := 2)).symm k).1 ((finProdFinEquiv (m := 5) (n := 2)).symm k).2

theorem kraus_pair (j : Setting) (a : Fin 2) :
    krausOperator (finProdFinEquiv (j,a)) = amplitude • outcomeOperator j a := by
  simp [krausOperator]

theorem scaled_sandwich (A X : Mat) :
    (amplitude • A) * X * (amplitude • A)ᴴ = (1/5 : ℂ) • (A * X * Aᴴ) := by
  simp only [Matrix.conjTranspose_smul, amplitude_real, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, amplitude_square]

theorem scaled_adjoint_product (A : Mat) :
    (amplitude • A)ᴴ * (amplitude • A) = (1/5 : ℂ) • (Aᴴ * A) := by
  simp only [Matrix.conjTranspose_smul, amplitude_real, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, amplitude_square]

theorem kraus_normalized : IsKrausChannel krausOperator := by
  unfold IsKrausChannel
  rw [← (finProdFinEquiv (m := 5) (n := 2)).sum_comp (fun k => (krausOperator k)ᴴ * krausOperator k)]
  simp only [Fintype.sum_prod_type, kraus_pair, scaled_adjoint_product,
    outcomeOperator_hermitian, outcomeOperator_idempotent, Fin.sum_univ_two,
    ← smul_add]
  simp only [outcomeOperator, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
  simp
  ext i j
  simp [Matrix.ofNat_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]

/-- Every one of the ten alternatives is retained by this normalized instrument. -/
def instrument : FiniteInstrument Q 10 where
  count := 1
  operators a _ := krausOperator a
  normalized := by simpa [IsKrausChannel] using kraus_normalized

/-- The one-outcome channel after both records have been discarded. -/
def channel : FiniteInstrument Q 1 := FiniteInstrument.singleton krausOperator kraus_normalized

theorem kraus_action (X : Mat) : krausMap krausOperator X = transfer X := by
  unfold krausMap
  rw [← (finProdFinEquiv (m := 5) (n := 2)).sum_comp (fun k => krausOperator k * X * (krausOperator k)ᴴ)]
  simp only [Fintype.sum_prod_type, kraus_pair, scaled_sandwich,
    outcomeOperator_hermitian, Fin.sum_univ_two, ← Finset.smul_sum]
  rw [transfer_apply]
  rfl

theorem channel_action (X : Mat) : channel.branch 0 X = transfer X := kraus_action X

theorem transfer_trace (X : Mat) : (transfer X).trace = X.trace := by
  have h := channel.sum_trace X
  simpa only [Fin.sum_univ_one, channel_action] using h

theorem pinching_one (j : Setting) : pinching j 1 = 1 := by
  rw [pinching_apply]
  simp only [Matrix.mul_one]
  have hc := outcomeOperator_idempotent j 1
  change (1-projector j) * (1-projector j) = 1-projector j at hc
  rw [projector_idempotent, hc]
  abel

theorem transfer_one : transfer 1 = 1 := by
  rw [transfer_apply]
  simp only [pinching_one]
  ext i j
  simp [Matrix.ofNat_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]

theorem transfer_invariant {X : Mat} (hX : X ∈ symmetricCarrier) :
    transfer X ∈ symmetricCarrier := by
  rw [transfer_apply]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro j _
  exact (branch_invariant j 0 hX).add (branch_invariant j 1 hX)

def restricted : symmetricCarrier →ₗ[ℂ] symmetricCarrier where
  toFun X := ⟨transfer X, transfer_invariant X.property⟩
  map_add' X Y := Subtype.ext (transfer.map_add X Y)
  map_smul' c X := Subtype.ext (transfer.map_smul c X)

/-- Conjugation through the existing genuine kernel quotient. -/
def quotientTransfer : FeatureSpace →ₗ[ℂ] FeatureSpace :=
  U.symm.toLinearMap.comp (restricted.comp U.toLinearMap)

theorem U_transfer (q : FeatureSpace) : (U (quotientTransfer q) : Mat) = transfer (U q) := by
  change (U (U.symm (restricted (U q))) : Mat) = _
  rw [U.apply_symm_apply]
  rfl

/-- Actual weighted Hilbert-Schmidt pairing, with no coordinate norm convention. -/
def pairing (X Y : Mat) : ℂ := ⟪operatorEmbedding X, operatorEmbedding Y⟫_ℂ

def hsNorm (X : Mat) : ℝ := ‖operatorEmbedding X‖

theorem pairing_trace (X Y : Mat) : pairing X Y = (Xᴴ * Y).trace / 3 :=
  operatorEmbedding_inner X Y

variable (E : Type*) [Fintype E] [DecidableEq E]

theorem pairing_self (X : Mat) : pairing X X = (hsNorm X ^ 2 : ℝ) := by
  rw [Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (operatorEmbedding X)

def iterate : ℕ → Mat →ₗ[ℂ] Mat
  | 0 => LinearMap.id
  | n+1 => (iterate n).comp transfer

theorem iterate_trace (n : ℕ) (X : Mat) : (iterate n X).trace = X.trace := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih => exact (ih (transfer X)).trans (transfer_trace X)

def quotientIterate : ℕ → FeatureSpace →ₗ[ℂ] FeatureSpace
  | 0 => LinearMap.id
  | n+1 => (quotientIterate n).comp quotientTransfer

theorem U_iterate (n : ℕ) (q : FeatureSpace) :
    (U (quotientIterate n q) : Mat) = iterate n (U q) := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    change (U (quotientIterate n (quotientTransfer q)) : Mat) = iterate n (transfer (U q))
    rw [ih, U_transfer]

def amplified : Matrix (Q × E) (Q × E) ℂ →ₗ[ℂ] Matrix (Q × E) (Q × E) ℂ where
  toFun := krausMap (fun k => krausOperator k ⊗ₖ (1 : Matrix E E ℂ))
  map_add' := krausMap_add _
  map_smul' := krausMap_smul _

/-- All correlated positive ambient inputs, with no carrier premise. -/
theorem amplified_positive {X : Matrix (Q × E) (Q × E) ℂ} (hX : X.PosSemidef) :
    (amplified E X).PosSemidef := krausMap_posSemidef _ hX

theorem amplified_block (X : Matrix (Q × E) (Q × E) ℂ) (e f : E) :
    FiniteQutritInvariantExamples.block E e f (amplified E X) =
      transfer (FiniteQutritInvariantExamples.block E e f X) := by
  change FiniteQutritInvariantExamples.block E e f (krausMap _ X) = _
  rw [FiniteQutritInvariantExamples.amplified_kraus_block, kraus_action]

theorem amplified_product (X : Mat) (σ : Matrix E E ℂ) :
    amplified E (X ⊗ₖ σ) = transfer X ⊗ₖ σ := by
  change krausMap _ _ = _
  rw [FiniteQutritInvariantExamples.amplified_channel_product, kraus_action]

def amplifiedIterate : ℕ → Matrix (Q × E) (Q × E) ℂ →ₗ[ℂ] Matrix (Q × E) (Q × E) ℂ
  | 0 => LinearMap.id
  | n+1 => (amplifiedIterate n).comp (amplified E)

/-- Every fresh setting/outcome record is retained at every intermediate node. -/
def recordTree : (n : ℕ) → Tree Q E 10 n
  | 0 => .done
  | n+1 => .node (localStep Q E 10 instrument) (fun _ => recordTree n)

/-- Each recorded outcome acts by its own Kraus operator. -/
theorem record_branch (a : Fin 10) (X : Matrix (Q × E) (Q × E) ℂ) :
    (localStep Q E 10 instrument).branch Q E 10 a X =
      (krausOperator a ⊗ₖ (1 : Matrix E E ℂ)) * X * (krausOperator a ⊗ₖ (1 : Matrix E E ℂ))ᴴ := by
  rw [localStep_branch]
  change (∑ _ : Fin 1, (krausOperator a ⊗ₖ (1 : Matrix E E ℂ)) * X *
    (krausOperator a ⊗ₖ (1 : Matrix E E ℂ))ᴴ) = _
  rw [Fin.sum_univ_one]

theorem record_branch_sum (X : Matrix (Q × E) (Q × E) ℂ) :
    (∑ a, (localStep Q E 10 instrument).branch Q E 10 a X) = amplified E X := by
  simp only [record_branch]
  rfl

end SKEFTHawking.QuantumNetwork.FiniteQutritAveragedTransfer
