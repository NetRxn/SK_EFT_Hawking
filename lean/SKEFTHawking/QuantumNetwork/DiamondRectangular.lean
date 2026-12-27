import SKEFTHawking.QuantumNetwork.TraceNormCongruence
import SKEFTHawking.QuantumNetwork.DiamondKrausCount

/-!
# Diamond distance for channels between systems of different dimension

(header completed below once the statements are fixed)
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

/-- The set defining `rectDiamondDist` is bounded above. -/
theorem rectDiamondDist_bddAbove [NeZero k] (A₁ : Fin m₁ → Matrix (Fin k) (Fin n) ℂ)
    (A₂ : Fin m₂ → Matrix (Fin k) (Fin n) ℂ) :
    BddAbove {d | ∃ ρ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ, IsDensityOperator ρ ∧
      d = traceDist (stabOut A₁ ρ) (stabOut A₂ ρ)} := by
  refine ⟨diamondDistGen (embedKraus A₁) (embedKraus A₂), ?_⟩
  rintro d ⟨ρ, hρ, rfl⟩
  obtain ⟨ρ', hρ', h⟩ := exists_embedded_input A₁ A₂ hρ
  rw [← h]
  exact le_diamondDistGen _ _ hρ'

/-- A positive semidefinite input of trace at most one does no better than a density operator. -/
theorem traceDist_stabOut_le_of_trace_le_one [NeZero k] (A₁ : Fin m₁ → Matrix (Fin k) (Fin n) ℂ)
    (A₂ : Fin m₂ → Matrix (Fin k) (Fin n) ℂ)
    {τ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ} (hτ : τ.PosSemidef) (ht : τ.trace.re ≤ 1) :
    traceDist (stabOut A₁ τ) (stabOut A₂ τ) ≤ rectDiamondDist A₁ A₂ := by
  have hnn : 0 ≤ rectDiamondDist A₁ A₂ := by
    apply Real.sSup_nonneg
    rintro d ⟨ρ, -, rfl⟩
    exact traceDist_nonneg _ _
  have htr : τ.trace = ((τ.trace.re : ℝ) : ℂ) := by
    have h := Complex.nonneg_iff.mp hτ.trace_nonneg
    exact Complex.ext rfl (by simpa using h.2.symm)
  have ht0 : 0 ≤ τ.trace.re := (Complex.nonneg_iff.mp hτ.trace_nonneg).1
  rcases ht0.eq_or_lt with h0 | hpos
  · have hz : τ = 0 := hτ.trace_eq_zero_iff.mp (by rw [htr, ← h0]; simp)
    rw [hz]
    simp [stabOut, traceDist, hnn]
  · set t := τ.trace.re with htdef
    obtain ⟨ρ, hρdef⟩ : ∃ ρ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ,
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
    have hle : traceDist (stabOut A₁ ρ) (stabOut A₂ ρ) ≤ rectDiamondDist A₁ A₂ :=
      le_csSup (rectDiamondDist_bddAbove A₁ A₂) ⟨ρ, hρ, rfl⟩
    have heq : traceDist (stabOut A₁ τ) (stabOut A₂ τ)
        = t * traceDist (stabOut A₁ ρ) (stabOut A₂ ρ) := by
      unfold traceDist
      rw [hτρ, stabOut_smul, stabOut_smul, ← smul_sub, traceNorm_smul_nonneg ht0]
      ring
    rw [heq]
    nlinarith [traceDist_nonneg (stabOut A₁ ρ) (stabOut A₂ ρ)]

/-! ## A larger ancilla does not help -/

theorem one_kronecker_conjTranspose_mul {γ α β : Type*} [Fintype γ] [DecidableEq γ] [Fintype α]
    [Fintype β] (R : Matrix α β ℂ) :
    ((1 : Matrix γ γ ℂ) ⊗ₖ R)ᴴ * ((1 : Matrix γ γ ℂ) ⊗ₖ R) = (1 : Matrix γ γ ℂ) ⊗ₖ (Rᴴ * R) := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

/-- **Every pure input of the embedded channels is matched by the rectangular distance.** The
compressed input is a vector on `ℂⁿ ⊗ ℂ^(n+k)`; writing it as `(1 ⊗ M)|Ω⟩` and replacing `M` by
`√(Mᴴ M)` moves it to `ℂⁿ ⊗ ℂⁿ` without changing the trace norm of the output difference
(`traceNorm_congruence_congr`). -/
theorem traceDist_embedKraus_pure_le [NeZero k] (A₁ : Fin m₁ → Matrix (Fin k) (Fin n) ℂ)
    (A₂ : Fin m₂ → Matrix (Fin k) (Fin n) ℂ)
    {ψ : Matrix (Fin (n + k) × Fin (n + k)) (Fin 1) ℂ} (hψ : ψᴴ * ψ = 1) :
    traceDist (krausMap (tensorKraus (embedKraus A₁)) (ψ * ψᴴ))
        (krausMap (tensorKraus (embedKraus A₂)) (ψ * ψᴴ))
      ≤ rectDiamondDist A₁ A₂ := by
  rw [traceDist_embedKraus]
  set C := (embIn n k)ᴴ ⊗ₖ (1 : Matrix (Fin (n + k)) (Fin (n + k)) ℂ) with hC
  obtain ⟨φ, hφ⟩ : ∃ φ : Matrix (Fin n × Fin (n + k)) (Fin 1) ℂ, φ = C * ψ := ⟨_, rfl⟩
  have hin : C * (ψ * ψᴴ) * Cᴴ = φ * φᴴ := by
    rw [hφ, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [hin]
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin (n + k)) (Fin n) ℂ, M = Matrix.of fun a i => φ (i, a) 0 :=
    ⟨_, rfl⟩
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
  rw [heq]
  have hτpsd : τ.PosSemidef := by
    rw [hτ, hΩ]
    have h := (Matrix.posSemidef_self_mul_conjTranspose (omegaVec n)).conjTranspose_mul_mul_same
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ S)ᴴ
    rwa [Matrix.conjTranspose_conjTranspose] at h
  refine traceDist_stabOut_le_of_trace_le_one A₁ A₂ hτpsd ?_
  -- the trace of `τ` is the squared norm of the compressed vector, at most one
  have h1 : τ.trace = (φ * φᴴ).trace := by
    rw [hτ, hφφ, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← hcong (Fin n), Matrix.mul_assoc,
      ← Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  set Q := embOut n k ⊗ₖ (1 : Matrix (Fin (n + k)) (Fin (n + k)) ℂ) with hQ
  have hCQ : Cᴴ * C = 1 - Q * Qᴴ := by
    rw [hC, hQ, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.one_kronecker_one,
      ← Matrix.sub_kronecker, ← embIn_mul_add_embOut_mul, add_sub_cancel_right]
  have h2 : (φ * φᴴ).trace = 1 - ((Qᴴ * ψ)ᴴ * (Qᴴ * ψ)).trace := by
    rw [hφ, Matrix.conjTranspose_mul, Matrix.trace_mul_comm,
      show ψᴴ * Cᴴ * (C * ψ) = ψᴴ * (Cᴴ * C) * ψ by simp only [Matrix.mul_assoc], hCQ,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hψ, Matrix.trace_sub, Matrix.trace_one,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp [Matrix.mul_assoc]
  have h3 := (Complex.nonneg_iff.mp
    (Matrix.posSemidef_conjTranspose_mul_self (Qᴴ * ψ)).trace_nonneg).1
  rw [h1, h2, Complex.sub_re, Complex.one_re]
  linarith

end SKEFTHawking.QuantumNetwork
