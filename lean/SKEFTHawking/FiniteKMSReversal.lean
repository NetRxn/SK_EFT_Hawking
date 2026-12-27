import SKEFTHawking.FiniteReflectedProcess

/-! Reversal of Kraus operators at a faithful state. The reverse of an operator `K` is
`R * Kᴴ * R⁻¹` with `R` the square root of the state. Reversal is an involution and reverses
products. The Kraus map of the reversed operators is the weighted Heisenberg map of the
original ones, `X ↦ Γ (heisenberg K (Γ⁻¹ X))`, and its Heisenberg map is the adjoint of the
original Heisenberg map for the form of the state. The reversed operators leave the state
stationary exactly when the family is complete, and they are complete exactly when the
original Kraus map leaves the state stationary. No stationarity is needed to define them.
For an instrument this gives the reversed instrument, which exists exactly when the sum of
the branches of the instrument leaves the state stationary; reversing it again returns the
instrument. The reversed operators have the same Kraus map exactly when the Kraus map
carries every weighted observable `Γ A` to the weighted image of `A` under its Heisenberg
map, as it does when the two maps are a reversible pair. -/

noncomputable section
open Matrix
open scoped ComplexOrder

namespace SKEFTHawking.FiniteKMSGeometry
open QuantumNetwork
open FinitePositiveKernel.GibbsObservable (Channel.heisenberg)
open FinitePositiveKernel.GibbsObservable.Channel (heisenberg_star)
open QuantumNetwork.FiniteAdaptiveProcessRobustness (heisenberg_trace)

/-- An observable that pairs with every input as a given observable pairs with the output
of the Kraus map of a family is the image of the given observable under the Heisenberg map
of the family. -/
theorem heisenberg_eq_of_dual {n : Type*} [Fintype n] {m : ℕ} (K : Fin m → Matrix n n ℂ)
    {A B : Matrix n n ℂ} (hdual : ∀ X, (A * krausMap K X).trace = (B * X).trace) :
    Channel.heisenberg K A = B := by
  classical
  exact Matrix.ext_iff_trace_mul_right.mpr fun X => by rw [heisenberg_trace, hdual]

namespace Root
variable {n : Type*} [Fintype n] [DecidableEq n] (S : Root n)

/-- The inverse of the square root of the state. -/
def Rinv : Matrix n n ℂ := S.Q⁻¹ * S.Q⁻¹

/-- The root of the state times its inverse is the identity. -/
theorem R_mul_Rinv : S.R * S.Rinv = 1 := by
  rw [R, Rinv, Matrix.mul_assoc, ← Matrix.mul_assoc S.Q S.Q⁻¹, S.Q_mul_inv, Matrix.one_mul,
    S.Q_mul_inv]

/-- The inverse of the root of the state times the root is the identity. -/
theorem Rinv_mul_R : S.Rinv * S.R = 1 := by
  rw [R, Rinv, Matrix.mul_assoc, ← Matrix.mul_assoc S.Q⁻¹ S.Q, S.inv_mul_Q, Matrix.one_mul,
    S.inv_mul_Q]

/-- The inverse of the square root of the state is its matrix inverse. -/
theorem Rinv_eq : S.Rinv = S.R⁻¹ := by
  rw [Rinv, R, Matrix.mul_inv_rev]

/-- The inverse of the root of the state is self-adjoint. -/
theorem Rinv_adjoint : S.Rinvᴴ = S.Rinv := by
  rw [Rinv, Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, S.Q_adjoint]

/-- The inverse of the weighting `Γ`. -/
def GammaInv : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := S.Rinv * X * S.Rinv
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

/-- The inverse of the state-side map sandwiches between two inverse roots. -/
theorem GammaInv_apply (X : Matrix n n ℂ) : S.GammaInv X = S.Rinv * X * S.Rinv := rfl

/-- The inverse of the state-side map undoes it. -/
theorem GammaInv_Gamma (A : Matrix n n ℂ) : S.GammaInv (S.Gamma A) = A := by
  rw [GammaInv_apply, Gamma_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, S.Rinv_mul_R,
    Matrix.one_mul, Matrix.mul_assoc, S.R_mul_Rinv, Matrix.mul_one]

/-- The state-side map undoes its inverse. -/
theorem Gamma_GammaInv (X : Matrix n n ℂ) : S.Gamma (S.GammaInv X) = X := by
  rw [GammaInv_apply, Gamma_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, S.R_mul_Rinv,
    Matrix.one_mul, Matrix.mul_assoc, S.Rinv_mul_R, Matrix.mul_one]

/-- The inverse of the state-side map sends the state to the identity. -/
theorem GammaInv_rho : S.GammaInv S.rho = 1 := by
  rw [← S.Gamma_one, GammaInv_Gamma]

/-- The inverse of the state-side map gives the identity exactly on the state. -/
theorem GammaInv_eq_one_iff (X : Matrix n n ℂ) : S.GammaInv X = 1 ↔ X = S.rho := by
  constructor
  · intro h
    rw [← S.Gamma_GammaInv X, h, Gamma_one]
  · intro h
    rw [h, GammaInv_rho]

/-- The inverse of the state-side map commutes with the adjoint. -/
theorem GammaInv_adjoint (X : Matrix n n ℂ) : (S.GammaInv X)ᴴ = S.GammaInv Xᴴ := by
  simp only [GammaInv_apply, Matrix.conjTranspose_mul, S.Rinv_adjoint, Matrix.mul_assoc]

/-- The form against the unweighted adjoint of a state-side operator is the trace pairing
with that operator. -/
theorem form_GammaInv (X A : Matrix n n ℂ) : S.form (S.GammaInv Xᴴ) A = (A * X).trace := by
  rw [form_eq_trace_Gamma, GammaInv_adjoint, Matrix.conjTranspose_conjTranspose,
    Gamma_GammaInv]

/-- The reverse of an operator `K` at the state: `R * Kᴴ * R⁻¹` with `R` the square root
of the state. The Kraus map of a reversed family is `X ↦ Γ (heisenberg K (Γ⁻¹ X))`, the
Petz formula when the family leaves the state unchanged; the reversed family is complete
only in that case. -/
def reverse (K : Matrix n n ℂ) : Matrix n n ℂ := S.R * Kᴴ * S.Rinv

/-- The adjoint of a reversed operator: the operator between the inverse root on the left
and the root on the right. -/
theorem reverse_conjTranspose (K : Matrix n n ℂ) : (S.reverse K)ᴴ = S.Rinv * K * S.R := by
  rw [reverse, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, S.Rinv_adjoint, S.R_adjoint, Matrix.mul_assoc]

/-- Reversal is an involution. -/
theorem reverse_reverse (K : Matrix n n ℂ) : S.reverse (S.reverse K) = K := by
  rw [reverse, reverse_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, S.R_mul_Rinv,
    Matrix.one_mul, Matrix.mul_assoc, S.R_mul_Rinv, Matrix.mul_one]

/-- The reversal of the identity is the identity. -/
theorem reverse_one : S.reverse 1 = 1 := by
  rw [reverse, Matrix.conjTranspose_one, Matrix.mul_one, S.R_mul_Rinv]

/-- Reversal reverses the order of a product. -/
theorem reverse_mul (K L : Matrix n n ℂ) :
    S.reverse (K * L) = S.reverse L * S.reverse K := by
  simp only [reverse, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc S.Rinv S.R, S.Rinv_mul_R, Matrix.one_mul]

/-- A reversed operator acting on a weighted observable is the weighted Heisenberg action
of the operator. -/
theorem reverse_mul_Gamma_mul (K A : Matrix n n ℂ) :
    S.reverse K * S.Gamma A * (S.reverse K)ᴴ = S.Gamma (Kᴴ * A * K) := by
  rw [reverse_conjTranspose, reverse, Gamma_apply, Gamma_apply]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc S.Rinv S.R, S.Rinv_mul_R, Matrix.one_mul,
    ← Matrix.mul_assoc S.R S.Rinv, S.R_mul_Rinv, Matrix.one_mul]

/-- The effect of a reversed operator is the unweighted output of the operator on the
state. -/
theorem reverse_gram (K : Matrix n n ℂ) :
    (S.reverse K)ᴴ * S.reverse K = S.GammaInv (K * S.rho * Kᴴ) := by
  rw [reverse_conjTranspose, reverse, GammaInv_apply, rho]
  simp only [Matrix.mul_assoc]

section Family
variable {m : ℕ} (K : Fin m → Matrix n n ℂ)

/-- The Kraus map of the reversed operators on a weighted observable. -/
theorem krausMap_reverse_Gamma (A : Matrix n n ℂ) :
    krausMap (fun z => S.reverse (K z)) (S.Gamma A) = S.Gamma (Channel.heisenberg K A) := by
  simp only [krausMap, Channel.heisenberg, reverse_mul_Gamma_mul, map_sum]

/-- The Kraus map of the reversed operators is the weighted Heisenberg map of the
operators. -/
theorem krausMap_reverse (X : Matrix n n ℂ) :
    krausMap (fun z => S.reverse (K z)) X =
      S.Gamma (Channel.heisenberg K (S.GammaInv X)) := by
  rw [← krausMap_reverse_Gamma, Gamma_GammaInv]

/-- Run from the state, the reversed operators produce the weighted effect of the
operators. -/
theorem krausMap_reverse_rho :
    krausMap (fun z => S.reverse (K z)) S.rho = S.Gamma (∑ z, (K z)ᴴ * K z) := by
  rw [krausMap_reverse, GammaInv_rho]
  simp only [Channel.heisenberg, Matrix.mul_one]

/-- The reversed operators leave the state stationary exactly when the family is
complete. -/
theorem krausMap_reverse_rho_iff :
    krausMap (fun z => S.reverse (K z)) S.rho = S.rho ↔ IsKrausChannel K := by
  rw [krausMap_reverse_rho]
  constructor
  · intro h
    have e := congrArg S.GammaInv h
    rwa [GammaInv_Gamma, GammaInv_rho] at e
  · exact fun h => by rw [show ∑ z, (K z)ᴴ * K z = 1 from h, Gamma_one]

/-- The total effect of the reversed operators is the unweighted output of the Kraus map
on the state. -/
theorem sum_reverse_gram :
    ∑ z, (S.reverse (K z))ᴴ * S.reverse (K z) = S.GammaInv (krausMap K S.rho) := by
  simp only [reverse_gram, krausMap, map_sum]

/-- The reversed operators are complete exactly when the Kraus map leaves the state
stationary. -/
theorem isKrausChannel_reverse_iff :
    IsKrausChannel (fun z => S.reverse (K z)) ↔ krausMap K S.rho = S.rho := by
  unfold IsKrausChannel
  rw [sum_reverse_gram, GammaInv_eq_one_iff]

/-- The Heisenberg map of the reversed operators is the unweighted Kraus map of the
operators on the weighted observable. -/
theorem heisenberg_reverse (A : Matrix n n ℂ) :
    Channel.heisenberg (fun z => S.reverse (K z)) A = S.GammaInv (krausMap K (S.Gamma A)) := by
  simp only [Channel.heisenberg, krausMap, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [reverse_conjTranspose, reverse, GammaInv_apply, Gamma_apply]
  simp only [Matrix.mul_assoc]

/-- The Heisenberg map of the reversed operators is the adjoint of the Heisenberg map of
the operators for the form of the state. -/
theorem form_heisenberg_reverse (A B : Matrix n n ℂ) :
    S.form (Channel.heisenberg (fun z => S.reverse (K z)) A) B =
      S.form A (Channel.heisenberg K B) := by
  rw [form_eq_trace_Gamma, form_eq_trace_Gamma, ← heisenberg_star, heisenberg_reverse,
    Gamma_GammaInv, heisenberg_trace]

/-- The reversed operators have the same Kraus map as the family exactly when the Kraus
map carries every weighted observable to the weighted image of the observable under the
Heisenberg map. -/
theorem krausMap_reverse_eq_iff :
    (∀ X, krausMap (fun z => S.reverse (K z)) X = krausMap K X) ↔
      ∀ A, krausMap K (S.Gamma A) = S.Gamma (Channel.heisenberg K A) := by
  constructor
  · intro h A
    rw [← h, krausMap_reverse_Gamma]
  · intro h X
    rw [krausMap_reverse, ← h, Gamma_GammaInv]

/-- When the Kraus map of the operators is the state map of a reversible pair, the
reversed operators have the same Kraus map. -/
theorem krausMap_reverse_of_reversiblePair {Φ Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (h : S.ReversiblePair Φ Ψ) (hΦ : ∀ X, krausMap K X = Φ X) (X : Matrix n n ℂ) :
    krausMap (fun z => S.reverse (K z)) X = krausMap K X := by
  refine (S.krausMap_reverse_eq_iff K).mpr (fun A => ?_) X
  rw [heisenberg_eq_of_dual K (B := Ψ A) fun X => by rw [hΦ, h.dual], hΦ, h.reverse]

end Family

section Instrument
variable {o : ℕ} (I : FiniteInstrument n o)

/-- The total effect of the reversed operators of an instrument is the unweighted sum of
its branches on the state. -/
theorem sum_reverse_gram_instrument :
    ∑ a, ∑ k, (S.reverse (I.operators a k))ᴴ * S.reverse (I.operators a k) =
      S.GammaInv (∑ a, I.branch a S.rho) := by
  simp only [sum_reverse_gram, FiniteInstrument.branch, map_sum]

/-- The reversed operators of an instrument are complete exactly when the sum of its
branches leaves the state stationary. -/
theorem reverse_normalized_iff :
    ∑ a, ∑ k, (S.reverse (I.operators a k))ᴴ * S.reverse (I.operators a k) = 1 ↔
      ∑ a, I.branch a S.rho = S.rho := by
  rw [sum_reverse_gram_instrument, GammaInv_eq_one_iff]

/-- The reversed instrument of an instrument whose branches together leave the state
stationary. -/
def reverseInstrument (hI : ∑ a, I.branch a S.rho = S.rho) : FiniteInstrument n o where
  count := I.count
  operators a k := S.reverse (I.operators a k)
  normalized := (S.reverse_normalized_iff I).mpr hI

/-- A branch of the reversed instrument is the weighted Heisenberg branch of the
instrument. -/
theorem reverseInstrument_branch (hI : ∑ a, I.branch a S.rho = S.rho) (a : Fin o)
    (X : Matrix n n ℂ) :
    (S.reverseInstrument I hI).branch a X =
      S.Gamma (Channel.heisenberg (I.operators a) (S.GammaInv X)) :=
  S.krausMap_reverse (I.operators a) X

/-- Run from the state, a branch of the reversed instrument is the weighted effect of the
outcome. -/
theorem reverseInstrument_branch_rho (hI : ∑ a, I.branch a S.rho = S.rho) (a : Fin o) :
    (S.reverseInstrument I hI).branch a S.rho =
      S.Gamma (∑ k, (I.operators a k)ᴴ * I.operators a k) :=
  S.krausMap_reverse_rho (I.operators a)

/-- The branches of the reversed instrument together leave the state stationary. -/
theorem sum_reverseInstrument_branch_rho (hI : ∑ a, I.branch a S.rho = S.rho) :
    ∑ a, (S.reverseInstrument I hI).branch a S.rho = S.rho := by
  simp only [reverseInstrument_branch_rho, ← map_sum]
  rw [I.normalized, Gamma_one]

/-- Reversing the reversed instrument returns the instrument. -/
theorem reverseInstrument_reverseInstrument (hI : ∑ a, I.branch a S.rho = S.rho) :
    S.reverseInstrument (S.reverseInstrument I hI)
      (S.sum_reverseInstrument_branch_rho I hI) = I := by
  obtain ⟨c, ops, hn⟩ := I
  simp only [reverseInstrument, reverse_reverse]

end Instrument

end Root

end SKEFTHawking.FiniteKMSGeometry
