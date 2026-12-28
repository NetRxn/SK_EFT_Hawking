import SKEFTHawking.QuantumNetwork.TraceNormCongruence
import SKEFTHawking.QuantumNetwork.DiamondKrausCount
import SKEFTHawking.QuantumNetwork.AncillaNecessity

/-!
# Diamond distance for channels between systems of different dimension, with any ancilla

`diamondDist` and `diamondDistGen` are typed for channels from `ℂⁿ` to itself, with an ancilla of
dimension `n`. Here the distance is defined for Kraus families `ℂⁿ → ℂᵏ` with counts `m₁`, `m₂`.

* `stabOut A ρ` : the stabilized output `∑ⱼ (Aⱼ ⊗ 1) ρ (Aⱼ ⊗ 1)ᴴ`, any index types.
* `rectDiamondDist` : supremum over density operators on `ℂⁿ ⊗ ℂⁿ` of the trace distance of the
  outputs on `ℂᵏ ⊗ ℂⁿ`. For `k = n` it is `diamondDistGen` by definition
  (`rectDiamondDist_eq_diamondDistGen`). For two channels it is half the diamond norm of the
  difference in the usual definition, over all inputs of trace norm at most one
  (`rectDiamondDist_eq_sSup_traceNorm_le_one`, `DiamondHermitianPreserving.lean`).
* `ancillaDiamondDist α` : the same with ancilla `ℂ^α`. No finite ancilla does better than `ℂⁿ`
  (`ancillaDiamondDist_le_rectDiamondDist`), and every ancilla of dimension at least `n` gives the
  same value (`ancillaDiamondDist_eq_rectDiamondDist`). A smaller one can give less:
  `ancillaDiamondDist_one_lt_benentiStrini`.
* `exists_pure_rectDiamondDist_eq` : the supremum is attained on a pure input.
* `rectDiamondDist_eq_diamondDistGen_embedKraus` : it is the square distance, in dimension
  `n + k`, of the families `embedKraus A`. This carries square theorems to the rectangular case.

No statement in this file about the distances needs trace preservation. The ancilla bound is the
Schmidt-decomposition argument in the form: `φ = (1 ⊗ M)|Ω⟩`, and the trace norm of
`(1 ⊗ M) Y (1 ⊗ M)ᴴ` depends only on `Mᴴ M` (`traceNorm_congruence_congr`), so `M` can be replaced
by the `n × n` matrix `√(Mᴴ M)`.

Invariants: kernel-pure `{propext, Classical.choice, Quot.sound}`; no project-local axioms;
no `maxHeartbeats`; no `native_decide`.
-/

namespace SKEFTHawking.QuantumNetwork

open Matrix
open scoped ComplexOrder Kronecker

/-! ## Stabilized action of a Kraus family of any shape, with any ancilla -/

section Stab

variable {ι κ κ' ι' α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype κ'] [DecidableEq κ'] [Fintype ι'] [DecidableEq ι']
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {m : ℕ}

/-- `(Φ ⊗ id_α)(ρ) = ∑ⱼ (Aⱼ ⊗ 1) ρ (Aⱼ ⊗ 1)ᴴ` for Kraus operators `Aⱼ : κ × ι` and ancilla `α`. -/
noncomputable def stabOut (A : Fin m → Matrix κ ι ℂ) (ρ : Matrix (ι × α) (ι × α) ℂ) :
    Matrix (κ × α) (κ × α) ℂ :=
  ∑ j, (A j ⊗ₖ (1 : Matrix α α ℂ)) * ρ * (A j ⊗ₖ (1 : Matrix α α ℂ))ᴴ

/-- Acting on the ancilla commutes with the stabilized map. -/
theorem stabOut_conj_ancilla (A : Fin m → Matrix κ ι ℂ) (R : Matrix α β ℂ)
    (ρ : Matrix (ι × β) (ι × β) ℂ) :
    stabOut A (((1 : Matrix ι ι ℂ) ⊗ₖ R) * ρ * ((1 : Matrix ι ι ℂ) ⊗ₖ R)ᴴ)
      = ((1 : Matrix κ κ ℂ) ⊗ₖ R) * stabOut A ρ * ((1 : Matrix κ κ ℂ) ⊗ₖ R)ᴴ := by
  unfold stabOut
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (A j ⊗ₖ (1 : Matrix α α ℂ)) * ((1 : Matrix ι ι ℂ) ⊗ₖ R)
      = ((1 : Matrix κ κ ℂ) ⊗ₖ R) * (A j ⊗ₖ (1 : Matrix β β ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one]
  have h' := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul] at h'
  calc (A j ⊗ₖ (1 : Matrix α α ℂ)) * (((1 : Matrix ι ι ℂ) ⊗ₖ R) * ρ * ((1 : Matrix ι ι ℂ) ⊗ₖ R)ᴴ)
        * (A j ⊗ₖ (1 : Matrix α α ℂ))ᴴ
      = ((A j ⊗ₖ (1 : Matrix α α ℂ)) * ((1 : Matrix ι ι ℂ) ⊗ₖ R)) * ρ
        * (((1 : Matrix ι ι ℂ) ⊗ₖ R)ᴴ * (A j ⊗ₖ (1 : Matrix α α ℂ))ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, h']; simp only [Matrix.mul_assoc]

omit [DecidableEq ι] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] [DecidableEq ι'] in
/-- Composing every Kraus operator with fixed maps on output and input. -/
theorem stabOut_conj_system (A : Fin m → Matrix κ ι ℂ) (P : Matrix κ' κ ℂ) (Q : Matrix ι ι' ℂ)
    (ρ : Matrix (ι' × α) (ι' × α) ℂ) :
    stabOut (fun j => P * A j * Q) ρ
      = (P ⊗ₖ (1 : Matrix α α ℂ))
        * stabOut A ((Q ⊗ₖ (1 : Matrix α α ℂ)) * ρ * (Q ⊗ₖ (1 : Matrix α α ℂ))ᴴ)
        * (P ⊗ₖ (1 : Matrix α α ℂ))ᴴ := by
  unfold stabOut
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (P * A j * Q) ⊗ₖ (1 : Matrix α α ℂ)
      = (P ⊗ₖ (1 : Matrix α α ℂ)) * (A j ⊗ₖ (1 : Matrix α α ℂ)) * (Q ⊗ₖ (1 : Matrix α α ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
  rw [h]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem stabOut_smul (A : Fin m → Matrix κ ι ℂ) (c : ℂ) (ρ : Matrix (ι × α) (ι × α) ℂ) :
    stabOut A (c • ρ) = c • stabOut A ρ := by
  unfold stabOut
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_smul, Matrix.smul_mul]

end Stab

/-- For a square family and ancilla `Fin n`, `stabOut` is the stabilized Kraus map. -/
theorem stabOut_eq_krausMap_tensorKraus {m n : ℕ} (K : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (ρ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) :
    stabOut K ρ = krausMap (tensorKraus K) ρ := rfl

/-! ## Embedding a channel from dimension `n` to dimension `k` into the square dimension `n + k` -/

variable {n k m m₁ m₂ : ℕ}

/-- The isometry placing the input space `ℂⁿ` in the first `n` coordinates of `ℂ^(n+k)`. -/
def embIn (n k : ℕ) : Matrix (Fin (n + k)) (Fin n) ℂ :=
  Matrix.of fun i j => if i = Fin.castAdd k j then 1 else 0

/-- The isometry placing the output space `ℂᵏ` in the last `k` coordinates of `ℂ^(n+k)`. -/
def embOut (n k : ℕ) : Matrix (Fin (n + k)) (Fin k) ℂ :=
  Matrix.of fun i j => if i = Fin.natAdd n j then 1 else 0

theorem embIn_isometry : (embIn n k)ᴴ * embIn n k = 1 := by
  ext a b
  simp [embIn, Matrix.mul_apply, Matrix.one_apply, eq_comm]

theorem embOut_isometry : (embOut n k)ᴴ * embOut n k = 1 := by
  ext a b
  simp [embOut, Matrix.mul_apply, Matrix.one_apply, eq_comm]

theorem embIn_mul_add_embOut_mul :
    embIn n k * (embIn n k)ᴴ + embOut n k * (embOut n k)ᴴ = 1 := by
  have hne : ∀ (x : Fin n) (y : Fin k), Fin.castAdd k x ≠ Fin.natAdd n y := fun x y h => by
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  have hne' : ∀ (x : Fin n) (y : Fin k), Fin.natAdd n y ≠ Fin.castAdd k x :=
    fun x y h => hne x y h.symm
  ext a b
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) b <;>
    simp [embIn, embOut, Matrix.mul_apply, Matrix.one_apply, hne, hne']

/-- Trace preservation for a rectangular Kraus family: `∑ⱼ Aⱼᴴ Aⱼ = 1`. -/
def IsRectKrausChannel (A : Fin m → Matrix (Fin k) (Fin n) ℂ) : Prop :=
  ∑ j, (A j)ᴴ * A j = 1

/-- The square Kraus family on `ℂ^(n+k)` extending a channel `ℂⁿ → ℂᵏ`: the given operators between
the embedded input and output, and `k` further operators sending the rest of the space to one
fixed output vector. The further operators do not depend on the channel. -/
noncomputable def embedKraus [NeZero k] (A : Fin m → Matrix (Fin k) (Fin n) ℂ) :
    Fin (m + k) → Matrix (Fin (n + k)) (Fin (n + k)) ℂ :=
  Fin.append (fun j => embOut n k * A j * (embIn n k)ᴴ)
    (fun l => embOut n k * Matrix.single (0 : Fin k) l (1 : ℂ) * (embOut n k)ᴴ)

theorem isKrausChannel_embedKraus [NeZero k] {A : Fin m → Matrix (Fin k) (Fin n) ℂ}
    (hA : IsRectKrausChannel A) : IsKrausChannel (embedKraus A) := by
  unfold IsKrausChannel embedKraus
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  have h1 : ∑ j, (embOut n k * A j * (embIn n k)ᴴ)ᴴ * (embOut n k * A j * (embIn n k)ᴴ)
      = embIn n k * (embIn n k)ᴴ := by
    have : ∀ j, (embOut n k * A j * (embIn n k)ᴴ)ᴴ * (embOut n k * A j * (embIn n k)ᴴ)
        = embIn n k * ((A j)ᴴ * A j) * (embIn n k)ᴴ := fun j => by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc embIn n k * ((A j)ᴴ * (embOut n k)ᴴ) * (embOut n k * A j * (embIn n k)ᴴ)
          = embIn n k * ((A j)ᴴ * ((embOut n k)ᴴ * embOut n k) * A j) * (embIn n k)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [embOut_isometry, Matrix.mul_one]
    simp_rw [this]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hA, Matrix.mul_one]
  have h2 : ∑ l : Fin k, (embOut n k * Matrix.single (0 : Fin k) l (1 : ℂ) * (embOut n k)ᴴ)ᴴ
        * (embOut n k * Matrix.single (0 : Fin k) l (1 : ℂ) * (embOut n k)ᴴ)
      = embOut n k * (embOut n k)ᴴ := by
    have : ∀ l : Fin k, (embOut n k * Matrix.single (0 : Fin k) l (1 : ℂ) * (embOut n k)ᴴ)ᴴ
          * (embOut n k * Matrix.single (0 : Fin k) l (1 : ℂ) * (embOut n k)ᴴ)
        = embOut n k * (Matrix.single l l (1 : ℂ)) * (embOut n k)ᴴ := fun l => by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc embOut n k * ((Matrix.single (0 : Fin k) l (1 : ℂ))ᴴ * (embOut n k)ᴴ)
            * (embOut n k * Matrix.single (0 : Fin k) l (1 : ℂ) * (embOut n k)ᴴ)
          = embOut n k * ((Matrix.single (0 : Fin k) l (1 : ℂ))ᴴ * ((embOut n k)ᴴ * embOut n k)
              * Matrix.single (0 : Fin k) l (1 : ℂ)) * (embOut n k)ᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [embOut_isometry, Matrix.mul_one, Matrix.conjTranspose_single,
            Matrix.single_mul_single_same, star_one, one_mul]
    simp_rw [this]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum]
    have hs : ∑ l : Fin k, Matrix.single l l (1 : ℂ) = 1 := by
      ext a b
      rw [Matrix.sum_apply]
      simp only [Matrix.single_apply, Matrix.one_apply]
      by_cases h : a = b
      · subst h; simp
      · simp only [h, ↓reduceIte]
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [ite_eq_right_iff]
        rintro ⟨rfl, rfl⟩
        exact absurd rfl h
    rw [hs, Matrix.mul_one]
  rw [h1, h2, embIn_mul_add_embOut_mul]

/-! ## The rectangular distance and its square form -/

/-- **Diamond distance between two channels `ℂⁿ → ℂᵏ`** given by Kraus families `A₁`, `A₂` (of any
counts): the supremum over input density operators on system ⊗ ancilla, ancilla of the input
dimension `n`, of the trace distance of the stabilized outputs on `ℂᵏ ⊗ ℂⁿ`. -/
noncomputable def rectDiamondDist (A₁ : Fin m₁ → Matrix (Fin k) (Fin n) ℂ)
    (A₂ : Fin m₂ → Matrix (Fin k) (Fin n) ℂ) : ℝ :=
  sSup {d | ∃ ρ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ, IsDensityOperator ρ ∧
    d = traceDist (stabOut A₁ ρ) (stabOut A₂ ρ)}

/-- For square channels this is `diamondDistGen`. -/
theorem rectDiamondDist_eq_diamondDistGen (K₁ : Fin m₁ → Matrix (Fin n) (Fin n) ℂ)
    (K₂ : Fin m₂ → Matrix (Fin n) (Fin n) ℂ) :
    rectDiamondDist K₁ K₂ = diamondDistGen K₁ K₂ := rfl

theorem krausMap_tensorKraus_append {N a b : ℕ} (F : Fin a → Matrix (Fin N) (Fin N) ℂ)
    (G : Fin b → Matrix (Fin N) (Fin N) ℂ) (ρ : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) :
    krausMap (tensorKraus (Fin.append F G)) ρ = stabOut F ρ + stabOut G ρ := by
  unfold krausMap tensorKraus stabOut
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem kronecker_one_isometry {ι κ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Fintype α] [DecidableEq α] {V : Matrix κ ι ℂ} (hV : Vᴴ * V = 1) :
    (V ⊗ₖ (1 : Matrix α α ℂ))ᴴ * (V ⊗ₖ (1 : Matrix α α ℂ)) = 1 := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hV,
    Matrix.one_mul, Matrix.one_kronecker_one]

theorem one_kronecker_isometry {ι κ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Fintype α] [DecidableEq α] {V : Matrix κ ι ℂ} (hV : Vᴴ * V = 1) :
    ((1 : Matrix α α ℂ) ⊗ₖ V)ᴴ * ((1 : Matrix α α ℂ) ⊗ₖ V) = 1 := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hV,
    Matrix.one_mul, Matrix.one_kronecker_one]

/-- **Output difference of the embedded channels.** It is the rectangular output difference on the
compressed input `(E_inᴴ ⊗ 1) ρ (E_in ⊗ 1)`, carried to the embedded output space. -/
theorem embedKraus_output_sub [NeZero k] (A₁ : Fin m₁ → Matrix (Fin k) (Fin n) ℂ)
    (A₂ : Fin m₂ → Matrix (Fin k) (Fin n) ℂ)
    (ρ : Matrix (Fin (n + k) × Fin (n + k)) (Fin (n + k) × Fin (n + k)) ℂ) :
    krausMap (tensorKraus (embedKraus A₁)) ρ - krausMap (tensorKraus (embedKraus A₂)) ρ
      = (embOut n k ⊗ₖ (1 : Matrix (Fin (n + k)) (Fin (n + k)) ℂ))
        * (stabOut A₁ (((embIn n k)ᴴ ⊗ₖ (1 : Matrix (Fin (n + k)) (Fin (n + k)) ℂ)) * ρ
              * ((embIn n k)ᴴ ⊗ₖ (1 : Matrix (Fin (n + k)) (Fin (n + k)) ℂ))ᴴ)
          - stabOut A₂ (((embIn n k)ᴴ ⊗ₖ (1 : Matrix (Fin (n + k)) (Fin (n + k)) ℂ)) * ρ
              * ((embIn n k)ᴴ ⊗ₖ (1 : Matrix (Fin (n + k)) (Fin (n + k)) ℂ))ᴴ))
        * (embOut n k ⊗ₖ (1 : Matrix (Fin (n + k)) (Fin (n + k)) ℂ))ᴴ := by
  unfold embedKraus
  rw [krausMap_tensorKraus_append, krausMap_tensorKraus_append, add_sub_add_right_eq_sub,
    stabOut_conj_system, stabOut_conj_system, Matrix.mul_sub, Matrix.sub_mul]

/-- The trace distance of the embedded outputs is that of the rectangular outputs on the
compressed input. -/
theorem traceDist_embedKraus [NeZero k] (A₁ : Fin m₁ → Matrix (Fin k) (Fin n) ℂ)
    (A₂ : Fin m₂ → Matrix (Fin k) (Fin n) ℂ)
    (ρ : Matrix (Fin (n + k) × Fin (n + k)) (Fin (n + k) × Fin (n + k)) ℂ) :
    traceDist (krausMap (tensorKraus (embedKraus A₁)) ρ) (krausMap (tensorKraus (embedKraus A₂)) ρ)
      = traceDist
          (stabOut A₁ (((embIn n k)ᴴ ⊗ₖ (1 : Matrix (Fin (n + k)) (Fin (n + k)) ℂ)) * ρ
              * ((embIn n k)ᴴ ⊗ₖ (1 : Matrix (Fin (n + k)) (Fin (n + k)) ℂ))ᴴ))
          (stabOut A₂ (((embIn n k)ᴴ ⊗ₖ (1 : Matrix (Fin (n + k)) (Fin (n + k)) ℂ)) * ρ
              * ((embIn n k)ᴴ ⊗ₖ (1 : Matrix (Fin (n + k)) (Fin (n + k)) ℂ))ᴴ)) := by
  unfold traceDist
  rw [embedKraus_output_sub, traceNorm_isometry_conj (kronecker_one_isometry embOut_isometry)]

/-! ## Every rectangular input has an embedded counterpart -/

/-- A density operator on `ℂⁿ ⊗ ℂⁿ` embeds into `ℂ^(n+k) ⊗ ℂ^(n+k)` with the same output trace
distance. -/
theorem exists_embedded_input [NeZero k] (A₁ : Fin m₁ → Matrix (Fin k) (Fin n) ℂ)
    (A₂ : Fin m₂ → Matrix (Fin k) (Fin n) ℂ)
    {ρ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ} (hρ : IsDensityOperator ρ) :
    ∃ ρ' : Matrix (Fin (n + k) × Fin (n + k)) (Fin (n + k) × Fin (n + k)) ℂ,
      IsDensityOperator ρ' ∧
      traceDist (krausMap (tensorKraus (embedKraus A₁)) ρ')
          (krausMap (tensorKraus (embedKraus A₂)) ρ')
        = traceDist (stabOut A₁ ρ) (stabOut A₂ ρ) := by
  set V := embIn n k ⊗ₖ embIn n k with hV
  have hVV : Vᴴ * V = 1 := by
    rw [hV, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, embIn_isometry,
      Matrix.one_kronecker_one]
  have hc : ((embIn n k)ᴴ ⊗ₖ (1 : Matrix (Fin (n + k)) (Fin (n + k)) ℂ)) * V
      = (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ embIn n k := by
    rw [hV, ← Matrix.mul_kronecker_mul, embIn_isometry, Matrix.one_mul]
  refine ⟨V * ρ * Vᴴ, ⟨?_, ?_⟩, ?_⟩
  · have h := hρ.1.conjTranspose_mul_mul_same Vᴴ
    rwa [Matrix.conjTranspose_conjTranspose] at h
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVV, Matrix.one_mul, hρ.2]
  · rw [traceDist_embedKraus]
    have hcomp : ((embIn n k)ᴴ ⊗ₖ (1 : Matrix (Fin (n + k)) (Fin (n + k)) ℂ)) * (V * ρ * Vᴴ)
          * ((embIn n k)ᴴ ⊗ₖ (1 : Matrix (Fin (n + k)) (Fin (n + k)) ℂ))ᴴ
        = ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ embIn n k) * ρ
          * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ embIn n k)ᴴ := by
      rw [← hc, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hcomp, stabOut_conj_ancilla, stabOut_conj_ancilla]
    unfold traceDist
    rw [← Matrix.sub_mul, ← Matrix.mul_sub,
      traceNorm_isometry_conj (one_kronecker_isometry embIn_isometry)]

/-! ## Attainment and boundedness -/

section Ancilla

variable {α : Type*} [Fintype α] [DecidableEq α]

open scoped Matrix.Norms.Frobenius in
theorem continuous_stabOut (A : Fin m → Matrix (Fin k) (Fin n) ℂ) :
    Continuous (stabOut (α := α) A) := by
  unfold stabOut
  fun_prop

/-- **Diamond distance with an arbitrary finite ancilla `α`**: the supremum over density operators
on `ℂⁿ ⊗ ℂ^α`. `rectDiamondDist` is the case `α = Fin n`. -/
noncomputable def ancillaDiamondDist (α : Type*) [Fintype α] [DecidableEq α]
    (A₁ : Fin m₁ → Matrix (Fin k) (Fin n) ℂ) (A₂ : Fin m₂ → Matrix (Fin k) (Fin n) ℂ) : ℝ :=
  sSup {d | ∃ ρ : Matrix (Fin n × α) (Fin n × α) ℂ, IsDensityOperator ρ ∧
    d = traceDist (stabOut A₁ ρ) (stabOut A₂ ρ)}

theorem ancillaDiamondDist_fin (A₁ : Fin m₁ → Matrix (Fin k) (Fin n) ℂ)
    (A₂ : Fin m₂ → Matrix (Fin k) (Fin n) ℂ) :
    ancillaDiamondDist (Fin n) A₁ A₂ = rectDiamondDist A₁ A₂ := rfl

open scoped Matrix.Norms.Frobenius in
theorem continuous_traceDist_stabOut (A₁ : Fin m₁ → Matrix (Fin k) (Fin n) ℂ)
    (A₂ : Fin m₂ → Matrix (Fin k) (Fin n) ℂ) :
    Continuous fun ρ : Matrix (Fin n × α) (Fin n × α) ℂ =>
      traceDist (stabOut A₁ ρ) (stabOut A₂ ρ) :=
  continuous_const.mul (continuous_traceNorm.comp
    ((continuous_stabOut A₁).sub (continuous_stabOut A₂)))

/-- The set defining `ancillaDiamondDist` is bounded above, for arbitrary Kraus families. -/
theorem ancillaDiamondDist_bddAbove (A₁ : Fin m₁ → Matrix (Fin k) (Fin n) ℂ)
    (A₂ : Fin m₂ → Matrix (Fin k) (Fin n) ℂ) :
    BddAbove {d | ∃ ρ : Matrix (Fin n × α) (Fin n × α) ℂ, IsDensityOperator ρ ∧
      d = traceDist (stabOut A₁ ρ) (stabOut A₂ ρ)} := by
  obtain ⟨B, hB⟩ :=
    (isCompact_isDensityOperator.image (continuous_traceDist_stabOut (α := α) A₁ A₂)).bddAbove
  refine ⟨B, ?_⟩
  rintro d ⟨σ, hσ, rfl⟩
  exact hB ⟨σ, hσ, rfl⟩

theorem le_ancillaDiamondDist (A₁ : Fin m₁ → Matrix (Fin k) (Fin n) ℂ)
    (A₂ : Fin m₂ → Matrix (Fin k) (Fin n) ℂ) {ρ : Matrix (Fin n × α) (Fin n × α) ℂ}
    (hρ : IsDensityOperator ρ) :
    traceDist (stabOut A₁ ρ) (stabOut A₂ ρ) ≤ ancillaDiamondDist α A₁ A₂ :=
  le_csSup (ancillaDiamondDist_bddAbove A₁ A₂) ⟨ρ, hρ, rfl⟩

theorem ancillaDiamondDist_nonneg (A₁ : Fin m₁ → Matrix (Fin k) (Fin n) ℂ)
    (A₂ : Fin m₂ → Matrix (Fin k) (Fin n) ℂ) : 0 ≤ ancillaDiamondDist α A₁ A₂ := by
  apply Real.sSup_nonneg
  rintro d ⟨ρ, -, rfl⟩
  exact traceDist_nonneg _ _

/-- A positive semidefinite input scales the distance by its trace. -/
theorem traceDist_stabOut_le_trace_mul (A₁ : Fin m₁ → Matrix (Fin k) (Fin n) ℂ)
    (A₂ : Fin m₂ → Matrix (Fin k) (Fin n) ℂ)
    {τ : Matrix (Fin n × α) (Fin n × α) ℂ} (hτ : τ.PosSemidef) :
    traceDist (stabOut A₁ τ) (stabOut A₂ τ) ≤ τ.trace.re * ancillaDiamondDist α A₁ A₂ := by
  have htr : τ.trace = ((τ.trace.re : ℝ) : ℂ) := by
    have h := Complex.nonneg_iff.mp hτ.trace_nonneg
    exact Complex.ext rfl (by simpa using h.2.symm)
  have ht0 : 0 ≤ τ.trace.re := (Complex.nonneg_iff.mp hτ.trace_nonneg).1
  rcases ht0.eq_or_lt with h0 | hpos
  · have hz : τ = 0 := hτ.trace_eq_zero_iff.mp (by rw [htr, ← h0]; simp)
    rw [hz]
    simp [stabOut, traceDist, traceNorm_posSemidef Matrix.PosSemidef.zero]
  · set t := τ.trace.re with htdef
    obtain ⟨ρ, hρdef⟩ : ∃ ρ : Matrix (Fin n × α) (Fin n × α) ℂ,
        ρ = ((t⁻¹ : ℝ) : ℂ) • τ := ⟨_, rfl⟩
    have hρ : IsDensityOperator ρ := by
      refine ⟨?_, ?_⟩
      · rw [hρdef]
        exact hτ.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr ht0))
      · rw [hρdef, Matrix.trace_smul, htr, smul_eq_mul, ← Complex.ofReal_mul,
          inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
    have hτρ : τ = ((t : ℝ) : ℂ) • ρ := by
      rw [hρdef, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one,
        one_smul]
    have heq : traceDist (stabOut A₁ τ) (stabOut A₂ τ)
        = t * traceDist (stabOut A₁ ρ) (stabOut A₂ ρ) := by
      unfold traceDist
      rw [hτρ, stabOut_smul, stabOut_smul, ← smul_sub, traceNorm_smul_nonneg ht0]
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (le_ancillaDiamondDist A₁ A₂ hρ) ht0

/-! ## The ancilla of the input dimension suffices -/

omit [DecidableEq α] in
theorem one_kronecker_conjTranspose_mul {γ β : Type*} [Fintype γ] [DecidableEq γ]
    [Fintype β] (R : Matrix α β ℂ) :
    ((1 : Matrix γ γ ℂ) ⊗ₖ R)ᴴ * ((1 : Matrix γ γ ℂ) ⊗ₖ R) = (1 : Matrix γ γ ℂ) ⊗ₖ (Rᴴ * R) := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

/-- **A pure input with any ancilla is matched by the ancilla `ℂⁿ`.** Write the vector as
`φ = (1 ⊗ M)|Ω⟩` and replace `M` by `√(Mᴴ M)`; by `traceNorm_congruence_congr` neither the trace
nor the trace norm of the output difference changes. -/
theorem traceDist_stabOut_pure_le (A₁ : Fin m₁ → Matrix (Fin k) (Fin n) ℂ)
    (A₂ : Fin m₂ → Matrix (Fin k) (Fin n) ℂ) (φ : Matrix (Fin n × α) (Fin 1) ℂ) :
    traceDist (stabOut A₁ (φ * φᴴ)) (stabOut A₂ (φ * φᴴ))
      ≤ (φ * φᴴ).trace.re * rectDiamondDist A₁ A₂ := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix α (Fin n) ℂ, M = Matrix.of fun a i => φ (i, a) 0 := ⟨_, rfl⟩
  have hvec : φ = ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ M) * omegaVec n := by
    ext ⟨i, a⟩ z
    rw [Subsingleton.elim z 0]
    simp [hM, Matrix.mul_apply, omegaVec, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
  have hG : (Mᴴ * M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  obtain ⟨S, hS⟩ : ∃ S : Matrix (Fin n) (Fin n) ℂ, S = psdSqrt hG := ⟨_, rfl⟩
  have hSS : Sᴴ * S = Mᴴ * M := by
    rw [hS, (psdSqrt_isHermitian hG).eq, psdSqrt_mul_self]
  set Ω := omegaVec n * (omegaVec n)ᴴ with hΩ
  have hφφ : φ * φᴴ = ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ M) * Ω
      * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ M)ᴴ := by
    rw [hvec, Matrix.conjTranspose_mul, hΩ]; simp only [Matrix.mul_assoc]
  obtain ⟨τ, hτ⟩ : ∃ τ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ,
      τ = ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ S) * Ω * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ S)ᴴ :=
    ⟨_, rfl⟩
  have hcong : ∀ (γ : Type) [Fintype γ] [DecidableEq γ],
      ((1 : Matrix γ γ ℂ) ⊗ₖ M)ᴴ * ((1 : Matrix γ γ ℂ) ⊗ₖ M)
        = ((1 : Matrix γ γ ℂ) ⊗ₖ S)ᴴ * ((1 : Matrix γ γ ℂ) ⊗ₖ S) := fun γ _ _ => by
    rw [one_kronecker_conjTranspose_mul, one_kronecker_conjTranspose_mul, hSS]
  have heq : traceDist (stabOut A₁ (φ * φᴴ)) (stabOut A₂ (φ * φᴴ))
      = traceDist (stabOut A₁ τ) (stabOut A₂ τ) := by
    unfold traceDist
    rw [hφφ, hτ, stabOut_conj_ancilla, stabOut_conj_ancilla, stabOut_conj_ancilla,
      stabOut_conj_ancilla, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.sub_mul,
      ← Matrix.mul_sub, traceNorm_congruence_congr (hcong (Fin k))]
  have hτpsd : τ.PosSemidef := by
    rw [hτ, hΩ]
    exact (Matrix.posSemidef_self_mul_conjTranspose (omegaVec n)).mul_mul_conjTranspose_same _
  have h1 : (φ * φᴴ).trace = τ.trace := by
    rw [hτ, hφφ, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hcong (Fin n),
      Matrix.trace_mul_comm _ (_)ᴴ, ← Matrix.mul_assoc]
    simp only [hΩ, Matrix.mul_assoc]
  rw [heq, h1]
  exact traceDist_stabOut_le_trace_mul A₁ A₂ hτpsd

/-- **Any positive semidefinite input, with any ancilla, is matched by the ancilla `ℂⁿ`**
(spectral decomposition and the triangle inequality). -/
theorem traceDist_stabOut_le (A₁ : Fin m₁ → Matrix (Fin k) (Fin n) ℂ)
    (A₂ : Fin m₂ → Matrix (Fin k) (Fin n) ℂ)
    {ρ : Matrix (Fin n × α) (Fin n × α) ℂ} (hρ : ρ.PosSemidef) :
    traceDist (stabOut A₁ ρ) (stabOut A₂ ρ) ≤ ρ.trace.re * rectDiamondDist A₁ A₂ := by
  set hA := hρ.isHermitian
  set lam := hA.eigenvalues with hlam
  set v := eigenColumn hA with hv
  have hdec : ρ = ∑ i, ((lam i : ℝ) : ℂ) • (v i * (v i)ᴴ) := eq_sum_eigenvalue_smul_proj hA
  have hsum : ρ.trace.re = ∑ i, lam i := by
    rw [hA.trace_eq_sum_eigenvalues, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
  have hlin : ∀ {m : ℕ} (A : Fin m → Matrix (Fin k) (Fin n) ℂ),
      stabOut A ρ = ∑ i, ((lam i : ℝ) : ℂ) • stabOut A (v i * (v i)ᴴ) := fun A => by
    conv_lhs => rw [hdec]
    unfold stabOut
    simp only [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul]
    exact Finset.sum_comm
  have hone : ∀ i, (v i * (v i)ᴴ).trace.re = 1 := fun i => by
    rw [Matrix.trace_mul_comm, eigenColumn_unit]; simp
  have hpt : ∀ i, traceNorm (stabOut A₁ (v i * (v i)ᴴ) - stabOut A₂ (v i * (v i)ᴴ))
      ≤ 2 * rectDiamondDist A₁ A₂ := fun i => by
    have h := traceDist_stabOut_pure_le A₁ A₂ (v i)
    rw [hone, one_mul] at h
    unfold traceDist at h
    linarith
  have hle : traceNorm (stabOut A₁ ρ - stabOut A₂ ρ)
      ≤ ∑ i, lam i * (2 * rectDiamondDist A₁ A₂) := by
    rw [hlin, hlin, ← Finset.sum_sub_distrib]
    simp only [← smul_sub]
    refine (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [traceNorm_smul_nonneg (hρ.eigenvalues_nonneg i)]
    exact mul_le_mul_of_nonneg_left (hpt i) (hρ.eigenvalues_nonneg i)
  rw [← Finset.sum_mul, ← hsum] at hle
  unfold traceDist
  linarith

/-- **No finite ancilla does better than one of the input dimension.** -/
theorem ancillaDiamondDist_le_rectDiamondDist (A₁ : Fin m₁ → Matrix (Fin k) (Fin n) ℂ)
    (A₂ : Fin m₂ → Matrix (Fin k) (Fin n) ℂ) :
    ancillaDiamondDist α A₁ A₂ ≤ rectDiamondDist A₁ A₂ := by
  refine Real.sSup_le ?_ (ancillaDiamondDist_nonneg (α := Fin n) A₁ A₂)
  rintro d ⟨ρ, hρ, rfl⟩
  have h := traceDist_stabOut_le A₁ A₂ hρ.1
  rwa [hρ.2, Complex.one_re, one_mul] at h

/-- **Every ancilla of dimension at least `n` gives the same distance.** -/
theorem ancillaDiamondDist_eq_rectDiamondDist (hα : n ≤ Fintype.card α)
    (A₁ : Fin m₁ → Matrix (Fin k) (Fin n) ℂ) (A₂ : Fin m₂ → Matrix (Fin k) (Fin n) ℂ) :
    ancillaDiamondDist α A₁ A₂ = rectDiamondDist A₁ A₂ := by
  refine le_antisymm (ancillaDiamondDist_le_rectDiamondDist A₁ A₂) ?_
  obtain ⟨f⟩ : Nonempty (Fin n ↪ α) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
  obtain ⟨V, hVdef⟩ : ∃ V : Matrix α (Fin n) ℂ, V = Matrix.of fun a i => if a = f i then 1 else 0 :=
    ⟨_, rfl⟩
  have hV : Vᴴ * V = 1 := by
    ext a b
    simp [hVdef, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  refine Real.sSup_le ?_ (ancillaDiamondDist_nonneg A₁ A₂)
  rintro d ⟨ρ, hρ, rfl⟩
  have hρ' : IsDensityOperator (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ V) * ρ
      * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ V)ᴴ) :=
    ⟨hρ.1.mul_mul_conjTranspose_same _, by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, one_kronecker_isometry hV, Matrix.one_mul,
        hρ.2]⟩
  refine le_trans (le_of_eq ?_) (le_ancillaDiamondDist A₁ A₂ hρ')
  unfold traceDist
  rw [stabOut_conj_ancilla, stabOut_conj_ancilla, ← Matrix.sub_mul, ← Matrix.mul_sub,
    traceNorm_isometry_conj (one_kronecker_isometry hV)]

end Ancilla

/-- **The rectangular distance is attained on a pure input.** Arbitrary Kraus families. -/
theorem exists_pure_rectDiamondDist_eq [NeZero n] (A₁ : Fin m₁ → Matrix (Fin k) (Fin n) ℂ)
    (A₂ : Fin m₂ → Matrix (Fin k) (Fin n) ℂ) :
    ∃ ψ : Matrix (Fin n × Fin n) (Fin 1) ℂ, ψᴴ * ψ = 1 ∧
      rectDiamondDist A₁ A₂ = traceDist (stabOut A₁ (ψ * ψᴴ)) (stabOut A₂ (ψ * ψᴴ)) := by
  obtain ⟨ρ, hρ, hmax⟩ := isCompact_isDensityOperator.exists_isMaxOn
    ⟨_, isDensityOperator_maxEntangled (n := n)⟩
    (continuous_traceDist_stabOut (α := Fin n) A₁ A₂).continuousOn
  set D := rectDiamondDist A₁ A₂ with hD
  have hval : D ≤ traceDist (stabOut A₁ ρ) (stabOut A₂ ρ) := by
    refine csSup_le ⟨_, _, isDensityOperator_maxEntangled (n := n), rfl⟩ ?_
    rintro d ⟨σ, hσ, rfl⟩
    exact hmax hσ
  set hA := hρ.1.isHermitian
  by_contra hcon
  have hlt : ∀ i, traceDist (stabOut A₁ (eigenColumn hA i * (eigenColumn hA i)ᴴ))
      (stabOut A₂ (eigenColumn hA i * (eigenColumn hA i)ᴴ)) < D := fun i =>
    lt_of_le_of_ne (le_ancillaDiamondDist A₁ A₂ (isDensityOperator_pure (eigenColumn_unit hA i)))
      fun h => hcon ⟨_, eigenColumn_unit hA i, h.symm⟩
  have hsum : ∑ i, hA.eigenvalues i = 1 := by
    have h := hA.trace_eq_sum_eigenvalues
    rw [hρ.2] at h
    have h2 : ((∑ i, hA.eigenvalues i : ℝ) : ℂ) = 1 := by rw [h]; push_cast; rfl
    exact_mod_cast h2
  have hlin : ∀ {m : ℕ} (A : Fin m → Matrix (Fin k) (Fin n) ℂ),
      stabOut A ρ = ∑ i, ((hA.eigenvalues i : ℝ) : ℂ)
        • stabOut A (eigenColumn hA i * (eigenColumn hA i)ᴴ) := fun A => by
    conv_lhs => rw [eq_sum_eigenvalue_smul_proj hA]
    unfold stabOut
    simp only [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul]
    exact Finset.sum_comm
  have hconv : traceDist (stabOut A₁ ρ) (stabOut A₂ ρ)
      ≤ ∑ i, hA.eigenvalues i * traceDist (stabOut A₁ (eigenColumn hA i * (eigenColumn hA i)ᴴ))
      (stabOut A₂ (eigenColumn hA i * (eigenColumn hA i)ᴴ)) := by
    unfold traceDist
    rw [hlin A₁, hlin A₂, ← Finset.sum_sub_distrib]
    simp only [← smul_sub]
    refine (mul_le_mul_of_nonneg_left (traceNorm_sum_le _ _) (by norm_num)).trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [traceNorm_smul_nonneg (hρ.1.eigenvalues_nonneg i)]
    ring
  obtain ⟨j, hj⟩ : ∃ j, 0 < hA.eigenvalues j := by
    by_contra hall
    simp only [not_exists, not_lt] at hall
    have : ∑ i, hA.eigenvalues i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
    linarith
  have hstrict := Finset.sum_lt_sum
    (fun i _ => mul_le_mul_of_nonneg_left (hlt i).le (hρ.1.eigenvalues_nonneg i))
    ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left (hlt j) hj⟩
  rw [← Finset.sum_mul, hsum, one_mul] at hstrict
  linarith

/-! ## The square form -/

/-- **The rectangular distance is the square distance of the embedded channels.** -/
theorem rectDiamondDist_eq_diamondDistGen_embedKraus [NeZero k]
    (A₁ : Fin m₁ → Matrix (Fin k) (Fin n) ℂ) (A₂ : Fin m₂ → Matrix (Fin k) (Fin n) ℂ) :
    rectDiamondDist A₁ A₂ = diamondDistGen (embedKraus A₁) (embedKraus A₂) := by
  have hnn : 0 ≤ diamondDistGen (embedKraus A₁) (embedKraus A₂) := by
    apply Real.sSup_nonneg
    rintro d ⟨ρ, -, rfl⟩
    exact traceDist_nonneg _ _
  refine le_antisymm (Real.sSup_le ?_ hnn)
    (Real.sSup_le ?_ (ancillaDiamondDist_nonneg (α := Fin n) A₁ A₂))
  · rintro d ⟨ρ, hρ, rfl⟩
    obtain ⟨ρ', hρ', h⟩ := exists_embedded_input A₁ A₂ hρ
    rw [← h]
    exact le_diamondDistGen _ _ hρ'
  · rintro d ⟨ρ, hρ, rfl⟩
    rw [traceDist_embedKraus]
    set C := (embIn n k)ᴴ ⊗ₖ (1 : Matrix (Fin (n + k)) (Fin (n + k)) ℂ) with hC
    set Q := (embOut n k)ᴴ ⊗ₖ (1 : Matrix (Fin (n + k)) (Fin (n + k)) ℂ) with hQ
    have hCQ : Cᴴ * C + Qᴴ * Q = 1 := by
      rw [hC, hQ, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, ← Matrix.add_kronecker, embIn_mul_add_embOut_mul, Matrix.one_kronecker_one]
    have htr : (C * ρ * Cᴴ).trace + (Q * ρ * Qᴴ).trace = 1 := by
      rw [Matrix.trace_mul_comm, Matrix.trace_mul_comm (Q * ρ), ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, ← Matrix.trace_add, ← Matrix.add_mul, hCQ, Matrix.one_mul, hρ.2]
    have hQ0 := (Complex.nonneg_iff.mp (hρ.1.mul_mul_conjTranspose_same Q).trace_nonneg).1
    have hle : (C * ρ * Cᴴ).trace.re ≤ 1 := by
      have := congrArg Complex.re htr
      rw [Complex.add_re, Complex.one_re] at this
      linarith
    refine (traceDist_stabOut_le A₁ A₂ (hρ.1.mul_mul_conjTranspose_same C)).trans ?_
    exact mul_le_of_le_one_left (ancillaDiamondDist_nonneg (α := Fin n) A₁ A₂) hle

/-- **A smaller ancilla can give less.** For the pair of Benenti and Strini a one-dimensional
ancilla (that is, none) gives strictly less than the ancilla of the input dimension. -/
theorem ancillaDiamondDist_one_lt_benentiStrini :
    ancillaDiamondDist (Fin 1) (pauliKraus benentiStriniP) (pauliKraus benentiStriniQ)
      < rectDiamondDist (pauliKraus benentiStriniP) (pauliKraus benentiStriniQ) := by
  have h1 : rectDiamondDist (pauliKraus benentiStriniP) (pauliKraus benentiStriniQ) = 1 :=
    diamondDist_benentiStrini
  rw [h1]
  refine lt_of_le_of_lt (b := 3 / 4) (Real.sSup_le ?_ (by norm_num)) (by norm_num)
  rintro d ⟨ρ, hρ, rfl⟩
  let e : Fin 2 ≃ Fin 2 × Fin 1 := (Equiv.prodUnique (Fin 2) (Fin 1)).symm
  have hσ : IsDensityOperator (ρ.submatrix e e) := ⟨hρ.1.submatrix _, by
    rw [← hρ.2]; simp [Matrix.trace, Fintype.sum_prod_type, e]⟩
  have hs : ∀ {m} (A : Fin m → Matrix (Fin 2) (Fin 2) ℂ),
      krausMap A (ρ.submatrix e e) = (stabOut A ρ).submatrix e e := fun A => by
    ext i j
    simp [krausMap, stabOut, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, e]
  have h := traceDist_benentiStrini_le hσ
  unfold traceDist at h ⊢
  rw [hs, hs] at h
  rw [← traceNorm_reindex_equiv e]
  exact h

end SKEFTHawking.QuantumNetwork
