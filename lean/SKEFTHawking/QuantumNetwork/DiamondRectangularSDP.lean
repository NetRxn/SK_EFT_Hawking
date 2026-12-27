import SKEFTHawking.QuantumNetwork.DiamondRectangular

/-!
# The semidefinite program for the diamond distance between channels `ℂⁿ → ℂᵏ`

`diamondDist_eq_choiSDP` is stated for channels from `ℂⁿ` to itself given with a common number of
Kraus operators. Here it is proved for channels `ℂⁿ → ℂᵏ` with any two Kraus counts. With
`C = J(Φ₁) − J(Φ₂)` on `ℂⁿ ⊗ ℂᵏ` (input factor first):

* `rectDiamondDist_eq_choiSDP` : `rectDiamondDist = inf { ‖Tr_out W‖ : W ⪰ 0, W ⪰ C }`;
* `isLeast_rectDual` : the infimum is attained;
* `isGreatest_rectPrimal` : `rectDiamondDist = max { Re tr(C X) : 0 ⪯ X ⪯ σ ⊗ 1, σ a density }`,
  attained by a feasible pair `(X, σ)`.

For `k = n` the Choi matrix and partial trace here are `choiMatrix` and `ptrace2` by definition
(`rectChoi_eq_choiMatrix`, `ptraceOut_eq_ptrace2`), so `diamondDist_eq_choiSDP` is the special case
`diamondDist_eq_choiSDP_of_rect`; `diamondDistGen_eq_choiSDP_of_rect` and
`primalSDPValue_eq_diamondDist_of_rect` do the same for two Kraus counts and for the primal value.
These are consistency checks, not independent proofs: the rectangular theorems are derived from the
square ones.

Method: the square theorem in dimension `n + k` applied to the families `embedKraus A`. Their Choi
difference is `V C Vᴴ` with `V = E_in ⊗ E_out` an isometry (`choiDiff_embedKraus`), feasible points
move forward by `V · Vᴴ` and back by `Vᴴ · V`.

Invariants: kernel-pure `{propext, Classical.choice, Quot.sound}`; no project-local axioms;
no `maxHeartbeats`; no `native_decide`.
-/

namespace SKEFTHawking.QuantumNetwork

open Matrix
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {n k m m₁ m₂ : ℕ}

/-! ## Kraus map, Choi matrix and output partial trace between different dimensions -/

/-- The map `X ↦ ∑ⱼ Aⱼ X Aⱼᴴ` of a rectangular Kraus family. -/
noncomputable def rectKrausMap (A : Fin m → Matrix (Fin k) (Fin n) ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin k) (Fin k) ℂ :=
  ∑ j, A j * X * (A j)ᴴ

/-- The Choi matrix of a map between matrix algebras, input factor first:
`J(Φ) (a,y) (b,y') = Φ(E_ab) y y'`. -/
noncomputable def rectChoi (Φ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin k) (Fin k) ℂ) :
    Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ :=
  fun p q => Φ (Matrix.single p.1 q.1 1) p.2 q.2

/-- Partial trace over the output factor. -/
noncomputable def ptraceOut (W : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ) :
    Matrix (Fin n) (Fin n) ℂ := fun a b => ∑ y, W (a, y) (b, y)

theorem rectChoi_eq_choiMatrix (K : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    rectChoi (rectKrausMap K) = choiMatrix (krausMap K) := rfl

theorem ptraceOut_eq_ptrace2 (W : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) :
    ptraceOut W = ptrace2 W := rfl

theorem rectChoi_rectKrausMap_apply (A : Fin m → Matrix (Fin k) (Fin n) ℂ) (a : Fin n) (y : Fin k)
    (b : Fin n) (y' : Fin k) :
    rectChoi (rectKrausMap A) (a, y) (b, y') = ∑ j, A j y a * star (A j y' b) := by
  simp only [rectChoi, rectKrausMap, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.single_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [ite_and]

theorem ptraceOut_posSemidef {W : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ} (hW : W.PosSemidef) :
    (ptraceOut W).PosSemidef := by
  have h : ptraceOut W = ∑ y, W.submatrix (fun a => (a, y)) (fun a => (a, y)) := by
    ext a b; simp [ptraceOut, Matrix.sum_apply]
  rw [h]
  exact Matrix.posSemidef_sum _ fun y _ => hW.submatrix _

/-! ## The embedding isometry on Choi matrices -/

/-- `E_in ⊗ E_out`, from `ℂⁿ ⊗ ℂᵏ` to `ℂ^(n+k) ⊗ ℂ^(n+k)`. -/
noncomputable def embChoi (n k : ℕ) : Matrix (Fin (n + k) × Fin (n + k)) (Fin n × Fin k) ℂ :=
  embIn n k ⊗ₖ embOut n k

theorem embChoi_isometry : (embChoi n k)ᴴ * embChoi n k = 1 := by
  rw [embChoi, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, embIn_isometry,
    embOut_isometry, Matrix.one_kronecker_one]

theorem embIn_star (i : Fin (n + k)) (j : Fin n) : star (embIn n k i j) = embIn n k i j := by
  simp only [embIn, Matrix.of_apply]; split_ifs <;> simp

/-- The Choi matrix of the family `E_out Aⱼ E_inᴴ` is `V J(A) Vᴴ`. -/
theorem choiMatrix_conj_embed (A : Fin m → Matrix (Fin k) (Fin n) ℂ) :
    choiMatrix (krausMap fun j => embOut n k * A j * (embIn n k)ᴴ)
      = embChoi n k * rectChoi (rectKrausMap A) * (embChoi n k)ᴴ := by
  obtain ⟨v, hv⟩ : ∃ v : Fin m → Matrix (Fin n × Fin k) (Fin 1) ℂ,
      ∀ j p z, v j p z = A j p.2 p.1 := ⟨fun j p _ => A j p.2 p.1, fun _ _ _ => rfl⟩
  have h1 : rectChoi (rectKrausMap A) = ∑ j, v j * (v j)ᴴ := by
    ext ⟨a, y⟩ ⟨b, y'⟩
    rw [rectChoi_rectKrausMap_apply]
    simp [hv, Matrix.sum_apply, Matrix.mul_apply]
  have h2 : ∀ (j) (p : Fin (n + k) × Fin (n + k)),
      (embOut n k * A j * (embIn n k)ᴴ) p.2 p.1 = (embChoi n k * v j) p 0 := fun j p => by
    simp only [Matrix.mul_apply, embChoi, hv, Matrix.kroneckerMap_apply,
      Matrix.conjTranspose_apply, embIn_star, Fintype.sum_prod_type, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => by ring
  have h3 : ∀ j, embChoi n k * (v j * (v j)ᴴ) * (embChoi n k)ᴴ
      = (embChoi n k * v j) * (embChoi n k * v j)ᴴ := fun j => by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [h1, Matrix.mul_sum, Matrix.sum_mul]
  ext ⟨a, y⟩ ⟨b, y'⟩
  rw [choiMatrix_krausMap_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h3, h2 j (a, y), h2 j (b, y'), Matrix.mul_apply (M := embChoi n k * v j), Fin.sum_univ_one,
    Matrix.conjTranspose_apply, starRingEnd_apply]

/-- **The Choi difference of the embedded channels** is `V C Vᴴ`. -/
theorem choiDiff_embedKraus [NeZero k] (A₁ : Fin m₁ → Matrix (Fin k) (Fin n) ℂ)
    (A₂ : Fin m₂ → Matrix (Fin k) (Fin n) ℂ) :
    choiMatrix (krausMap (embedKraus A₁)) - choiMatrix (krausMap (embedKraus A₂))
      = embChoi n k * (rectChoi (rectKrausMap A₁) - rectChoi (rectKrausMap A₂))
        * (embChoi n k)ᴴ := by
  rw [Matrix.mul_sub, Matrix.sub_mul, ← choiMatrix_conj_embed, ← choiMatrix_conj_embed]
  ext ⟨a, y⟩ ⟨b, y'⟩
  simp only [Matrix.sub_apply, choiMatrix_krausMap_apply, embedKraus, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right]
  ring

/-- The compression `Vᴴ W V` is a submatrix. -/
theorem embChoi_compress (W : Matrix (Fin (n + k) × Fin (n + k)) (Fin (n + k) × Fin (n + k)) ℂ) :
    (embChoi n k)ᴴ * W * embChoi n k
      = W.submatrix (fun p : Fin n × Fin k => (Fin.castAdd k p.1, Fin.natAdd n p.2))
          (fun p : Fin n × Fin k => (Fin.castAdd k p.1, Fin.natAdd n p.2)) := by
  ext ⟨a, y⟩ ⟨b, y'⟩
  simp [embChoi, Matrix.mul_apply, embIn, embOut, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.conjTranspose_apply, apply_ite (star : ℂ → ℂ)]

theorem embIn_compress (M : Matrix (Fin (n + k)) (Fin (n + k)) ℂ) :
    (embIn n k)ᴴ * M * embIn n k = M.submatrix (Fin.castAdd k) (Fin.castAdd k) := by
  ext a b
  simp [Matrix.mul_apply, embIn, Matrix.conjTranspose_apply, apply_ite (star : ℂ → ℂ)]

/-- Forward: `Tr₂ (V W Vᴴ) = E_in (Tr_out W) E_inᴴ`. -/
theorem ptrace2_embChoi_conj (W : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ) :
    ptrace2 (embChoi n k * W * (embChoi n k)ᴴ) = embIn n k * ptraceOut W * (embIn n k)ᴴ := by
  have hne : ∀ (x : Fin n) (y : Fin k), Fin.castAdd k x ≠ Fin.natAdd n y := fun x y h => by
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  have hO0 : ∀ x y, embOut n k (Fin.castAdd k x) y = 0 := fun x y => by simp [embOut, hne]
  have hO1 : ∀ x y, embOut n k (Fin.natAdd n x) y = if x = y then 1 else 0 := fun x y => by
    simp [embOut]
  ext a b
  simp only [ptrace2, Matrix.mul_apply, embChoi, Matrix.kroneckerMap_apply,
      Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_add, hO0, hO1, ptraceOut]
  simp [Finset.sum_mul, Finset.mul_sum, embIn_star, apply_ite (star : ℂ → ℂ)]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Backward: `Tr_out (Vᴴ W V) ⪯ E_inᴴ (Tr₂ W) E_in` for `W ⪰ 0`; the difference is the partial
trace over the output coordinates that `V` leaves out. -/
theorem ptraceOut_compress_le
    {W : Matrix (Fin (n + k) × Fin (n + k)) (Fin (n + k) × Fin (n + k)) ℂ} (hW : W.PosSemidef) :
    ((embIn n k)ᴴ * ptrace2 W * embIn n k
      - ptraceOut ((embChoi n k)ᴴ * W * embChoi n k)).PosSemidef := by
  have h : (embIn n k)ᴴ * ptrace2 W * embIn n k - ptraceOut ((embChoi n k)ᴴ * W * embChoi n k)
      = ∑ x : Fin n, W.submatrix (fun a : Fin n => (Fin.castAdd k a, Fin.castAdd k x))
          (fun a : Fin n => (Fin.castAdd k a, Fin.castAdd k x)) := by
    rw [embIn_compress, embChoi_compress]
    ext a b
    simp [ptrace2, ptraceOut, Fin.sum_univ_add, Matrix.sum_apply]
  rw [h]
  exact Matrix.posSemidef_sum _ fun x _ => hW.submatrix _

/-! ## Operator-norm facts -/

/-- An isometry has operator norm at most one. -/
theorem norm_isometry_le_one {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Nonempty ι] {V : Matrix κ ι ℂ} (hV : Vᴴ * V = 1) : ‖V‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self V
  rw [hV, norm_one] at h
  nlinarith [norm_nonneg V]

/-- `‖V M Vᴴ‖ ≤ ‖M‖` for an isometry `V`. -/
theorem norm_isometry_conj_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Nonempty ι] {V : Matrix κ ι ℂ} (hV : Vᴴ * V = 1) (M : Matrix ι ι ℂ) :
    ‖V * M * Vᴴ‖ ≤ ‖M‖ := by
  have h1 := norm_isometry_le_one hV
  have h2 : ‖Vᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  calc ‖V * M * Vᴴ‖ ≤ ‖V * M‖ * ‖Vᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖V‖ * ‖M‖) * ‖Vᴴ‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
    _ ≤ (1 * ‖M‖) * 1 := by gcongr
    _ = ‖M‖ := by ring

/-- `‖Vᴴ M V‖ ≤ ‖M‖` for an isometry `V`. -/
theorem norm_isometry_compress_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Nonempty ι] {V : Matrix κ ι ℂ} (hV : Vᴴ * V = 1) (M : Matrix κ κ ℂ) :
    ‖Vᴴ * M * V‖ ≤ ‖M‖ := by
  have h1 := norm_isometry_le_one hV
  have h2 : ‖Vᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  calc ‖Vᴴ * M * V‖ ≤ ‖Vᴴ * M‖ * ‖V‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Vᴴ‖ * ‖M‖) * ‖V‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
    _ ≤ (1 * ‖M‖) * 1 := by gcongr
    _ = ‖M‖ := by ring

/-- The operator norm is monotone on positive semidefinite matrices. -/
theorem l2opNorm_mono_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hAB : (B - A).PosSemidef) : ‖A‖ ≤ ‖B‖ := by
  have hB : B.PosSemidef := by simpa using hAB.add hA
  refine l2opNorm_le_of_loewner (norm_nonneg B) hA ?_
  have h := (norm_smul_one_sub_self_posSemidef hB.isHermitian).add hAB
  rwa [sub_add_sub_cancel] at h

/-! ## Reduction to the square theorem -/

/-- The square families with a common Kraus count used in the reduction. -/
theorem exists_square_reduction [NeZero k] {A₁ : Fin m₁ → Matrix (Fin k) (Fin n) ℂ}
    {A₂ : Fin m₂ → Matrix (Fin k) (Fin n) ℂ} (hA₁ : IsRectKrausChannel A₁)
    (hA₂ : IsRectKrausChannel A₂) :
    ∃ K₁ K₂ : Fin (m₁ + k + (m₂ + k)) → Matrix (Fin (n + k)) (Fin (n + k)) ℂ,
      IsKrausChannel K₁ ∧ IsKrausChannel K₂ ∧ rectDiamondDist A₁ A₂ = diamondDist K₁ K₂ ∧
      choiMatrix (krausMap K₁) - choiMatrix (krausMap K₂)
        = embChoi n k * (rectChoi (rectKrausMap A₁) - rectChoi (rectKrausMap A₂))
          * (embChoi n k)ᴴ := by
  refine ⟨padKraus (embedKraus A₁) (m₂ + k), padKrausLeft (m₁ + k) (embedKraus A₂),
    (isKrausChannel_padKraus _).mpr (isKrausChannel_embedKraus hA₁),
    (isKrausChannel_padKrausLeft _).mpr (isKrausChannel_embedKraus hA₂), ?_, ?_⟩
  · rw [rectDiamondDist_eq_diamondDistGen_embedKraus, diamondDistGen_eq_pad]
  · rw [krausMap_padKraus, krausMap_padKrausLeft, choiDiff_embedKraus]

/-- A trace-preserving family on a nonzero input space has a nonzero output space. -/
theorem IsRectKrausChannel.neZero [NeZero n] {A : Fin m → Matrix (Fin k) (Fin n) ℂ}
    (hA : IsRectKrausChannel A) : NeZero k := by
  refine ⟨fun hk => ?_⟩
  subst hk
  have h := congrFun (congrFun hA 0) 0
  simp [Matrix.sum_apply] at h

/-! ## The dual program -/

/-- **The dual program is attained and its value is the diamond distance:**
`rectDiamondDist = min { ‖Tr_out W‖ : W ⪰ 0, W ⪰ J(Φ₁) − J(Φ₂) }` for two channels `ℂⁿ → ℂᵏ`. -/
theorem isLeast_rectDual [NeZero n] {A₁ : Fin m₁ → Matrix (Fin k) (Fin n) ℂ}
    {A₂ : Fin m₂ → Matrix (Fin k) (Fin n) ℂ} (hA₁ : IsRectKrausChannel A₁)
    (hA₂ : IsRectKrausChannel A₂) :
    IsLeast {r | ∃ W : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ, W.PosSemidef ∧
      (W - (rectChoi (rectKrausMap A₁) - rectChoi (rectKrausMap A₂))).PosSemidef ∧
      r = ‖ptraceOut W‖} (rectDiamondDist A₁ A₂) := by
  have : NeZero k := hA₁.neZero
  have : NeZero (n + k) := ⟨by have := NeZero.ne n; omega⟩
  obtain ⟨K₁, K₂, hK₁, hK₂, hD, hC⟩ := exists_square_reduction hA₁ hA₂
  set C := rectChoi (rectKrausMap A₁) - rectChoi (rectKrausMap A₂) with hCdef
  have hlow : ∀ W : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ, W.PosSemidef →
      (W - C).PosSemidef → rectDiamondDist A₁ A₂ ≤ ‖ptraceOut W‖ := fun W hW hWC => by
    rw [hD]
    refine (diamondDist_le_dual_witness hK₁ hK₂
      (hW.mul_mul_conjTranspose_same (embChoi n k)) ?_).trans ?_
    · rw [hC, ← Matrix.sub_mul, ← Matrix.mul_sub]
      exact hWC.mul_mul_conjTranspose_same _
    · rw [ptrace2_embChoi_conj]
      exact norm_isometry_conj_le embIn_isometry _
  refine ⟨?_, ?_⟩
  · obtain ⟨W, hW, hWC, hval⟩ := exists_choiDualValue_eq K₁ K₂
    have hX : ((embChoi n k)ᴴ * W * embChoi n k).PosSemidef := hW.conjTranspose_mul_mul_same _
    have hXC : ((embChoi n k)ᴴ * W * embChoi n k - C).PosSemidef := by
      have h := hWC.conjTranspose_mul_mul_same (embChoi n k)
      rwa [hC, Matrix.mul_sub, Matrix.sub_mul,
        show (embChoi n k)ᴴ * (embChoi n k * C * (embChoi n k)ᴴ) * embChoi n k
          = ((embChoi n k)ᴴ * embChoi n k) * C * ((embChoi n k)ᴴ * embChoi n k) by
            simp only [Matrix.mul_assoc],
        embChoi_isometry, Matrix.one_mul, Matrix.mul_one] at h
    refine ⟨_, hX, hXC, le_antisymm (hlow _ hX hXC) ?_⟩
    calc ‖ptraceOut ((embChoi n k)ᴴ * W * embChoi n k)‖
        ≤ ‖(embIn n k)ᴴ * ptrace2 W * embIn n k‖ :=
          l2opNorm_mono_of_posSemidef (ptraceOut_posSemidef hX) (ptraceOut_compress_le hW)
      _ ≤ ‖ptrace2 W‖ := norm_isometry_compress_le embIn_isometry _
      _ = rectDiamondDist A₁ A₂ := by rw [hval, hD, diamondDist_eq_choiSDP hK₁ hK₂]
  · rintro r ⟨W, hW, hWC, rfl⟩
    exact hlow W hW hWC

/-- **Semidefinite program for channels `ℂⁿ → ℂᵏ` with Kraus counts `m₁`, `m₂`:**
`rectDiamondDist Φ₁ Φ₂ = inf { ‖Tr_out W‖ : W ⪰ 0, W ⪰ J(Φ₁) − J(Φ₂) }`. -/
theorem rectDiamondDist_eq_choiSDP [NeZero n] {A₁ : Fin m₁ → Matrix (Fin k) (Fin n) ℂ}
    {A₂ : Fin m₂ → Matrix (Fin k) (Fin n) ℂ} (hA₁ : IsRectKrausChannel A₁)
    (hA₂ : IsRectKrausChannel A₂) :
    rectDiamondDist A₁ A₂
      = sInf {r | ∃ W : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ, W.PosSemidef ∧
          (W - (rectChoi (rectKrausMap A₁) - rectChoi (rectKrausMap A₂))).PosSemidef ∧
          r = ‖ptraceOut W‖} :=
  (isLeast_rectDual hA₁ hA₂).csInf_eq.symm

/-- The square, common-count theorem `diamondDist_eq_choiSDP` is the case `k = n`, `m₁ = m₂`. -/
theorem diamondDist_eq_choiSDP_of_rect [NeZero n] {K₁ K₂ : Fin m → Matrix (Fin n) (Fin n) ℂ}
    (hK₁ : IsKrausChannel K₁) (hK₂ : IsKrausChannel K₂) :
    diamondDist K₁ K₂ = choiDualValue K₁ K₂ :=
  rectDiamondDist_eq_choiSDP (A₁ := K₁) (A₂ := K₂) hK₁ hK₂

/-- The square theorem `diamondDistGen_eq_choiSDP` for two Kraus counts is the case `k = n`. -/
theorem diamondDistGen_eq_choiSDP_of_rect [NeZero n] {K₁ : Fin m₁ → Matrix (Fin n) (Fin n) ℂ}
    {K₂ : Fin m₂ → Matrix (Fin n) (Fin n) ℂ} (hK₁ : IsKrausChannel K₁) (hK₂ : IsKrausChannel K₂) :
    diamondDistGen K₁ K₂
      = sInf {r | ∃ W : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ, W.PosSemidef ∧
          (W - (choiMatrix (krausMap K₁) - choiMatrix (krausMap K₂))).PosSemidef ∧
          r = ‖ptrace2 W‖} :=
  rectDiamondDist_eq_choiSDP hK₁ hK₂

/-! ## The primal program -/

/-- **The primal program is attained and its value is the diamond distance:**
`rectDiamondDist = max { Re tr((J(Φ₁) − J(Φ₂)) X) : 0 ⪯ X ⪯ σ ⊗ 1, σ a density operator }`. -/
theorem isGreatest_rectPrimal [NeZero n] {A₁ : Fin m₁ → Matrix (Fin k) (Fin n) ℂ}
    {A₂ : Fin m₂ → Matrix (Fin k) (Fin n) ℂ} (hA₁ : IsRectKrausChannel A₁)
    (hA₂ : IsRectKrausChannel A₂) :
    IsGreatest {r | ∃ (X : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ) (σ : Matrix (Fin n) (Fin n) ℂ),
      X.PosSemidef ∧ IsDensityOperator σ ∧ (σ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) - X).PosSemidef ∧
      r = ((rectChoi (rectKrausMap A₁) - rectChoi (rectKrausMap A₂)) * X).trace.re}
      (rectDiamondDist A₁ A₂) := by
  have : NeZero k := hA₁.neZero
  have : NeZero (n + k) := ⟨by have := NeZero.ne n; omega⟩
  obtain ⟨K₁, K₂, hK₁, hK₂, hD, hC⟩ := exists_square_reduction hA₁ hA₂
  set C := rectChoi (rectKrausMap A₁) - rectChoi (rectKrausMap A₂) with hCdef
  set V := embChoi n k with hV
  refine ⟨?_, ?_⟩
  · obtain ⟨X, σ, hX, hσ, hle, -, hval⟩ := exists_primalSDP_optimum hK₁ hK₂
    set σ₀ := (embIn n k)ᴴ * σ * embIn n k with hσ₀
    have hσ₀p : σ₀.PosSemidef := hσ.1.conjTranspose_mul_mul_same _
    have hσ₀t : σ₀.trace + ((embOut n k)ᴴ * σ * embOut n k).trace = 1 := by
      rw [hσ₀, Matrix.trace_mul_comm, Matrix.trace_mul_comm ((embOut n k)ᴴ * σ),
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.trace_add, ← Matrix.add_mul,
        embIn_mul_add_embOut_mul, Matrix.one_mul, hσ.2]
    -- complete `σ₀` to a density operator with a multiple of the identity
    set c := (((embOut n k)ᴴ * σ * embOut n k).trace) / (n : ℂ) with hc
    have hc0 : 0 ≤ c := by
      have h := (hσ.1.conjTranspose_mul_mul_same (embOut n k)).trace_nonneg
      rw [hc, div_eq_mul_inv]
      exact mul_nonneg h (by rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]; exact
        Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg n)))
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    refine ⟨Vᴴ * X * V, σ₀ + c • 1, hX.conjTranspose_mul_mul_same _,
      ⟨hσ₀p.add (Matrix.PosSemidef.one.smul hc0), ?_⟩, ?_, ?_⟩
    · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, hc,
        div_mul_cancel₀ _ hn, hσ₀t]
    · have h1 := hle.conjTranspose_mul_mul_same V
      have h2 : Vᴴ * (σ ⊗ₖ (1 : Matrix (Fin (n + k)) (Fin (n + k)) ℂ)) * V
          = σ₀ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) := by
        rw [hV, embChoi, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul, Matrix.mul_one, embOut_isometry]
      rw [Matrix.mul_sub, Matrix.sub_mul, h2] at h1
      have h3 := h1.add ((Matrix.PosSemidef.one (n := Fin n × Fin k) (R := ℂ)).smul hc0)
      rw [Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.one_kronecker_one]
      convert h3 using 1
      abel
    · rw [hD, ← hval, hC]
      congr 1
      rw [Matrix.mul_assoc (V * C), Matrix.mul_assoc V, Matrix.trace_mul_comm V]
      simp only [Matrix.mul_assoc]
  · rintro r ⟨X, σ, hX, hσ, hle, rfl⟩
    have hσ' : IsDensityOperator (embIn n k * σ * (embIn n k)ᴴ) :=
      ⟨hσ.1.mul_mul_conjTranspose_same _, by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, embIn_isometry, Matrix.one_mul, hσ.2]⟩
    have hO : (1 - embOut n k * (embOut n k)ᴴ).PosSemidef := by
      rw [← embIn_mul_add_embOut_mul (n := n) (k := k), add_sub_cancel_right]
      exact Matrix.posSemidef_self_mul_conjTranspose _
    have hle' : ((embIn n k * σ * (embIn n k)ᴴ) ⊗ₖ (1 : Matrix (Fin (n + k)) (Fin (n + k)) ℂ)
        - V * X * Vᴴ).PosSemidef := by
      have h1 := hle.mul_mul_conjTranspose_same V
      have h2 : V * (σ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * Vᴴ
          = (embIn n k * σ * (embIn n k)ᴴ) ⊗ₖ (embOut n k * (embOut n k)ᴴ) := by
        rw [hV, embChoi, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      rw [Matrix.mul_sub, Matrix.sub_mul, h2] at h1
      have h3 := (hσ'.1.kronecker hO).add h1
      convert h3 using 1
      rw [← add_sub_assoc, ← Matrix.kronecker_add, sub_add_cancel]
    have h := re_trace_choiDiff_mul_le_diamondDist hK₁ hK₂ hσ'
      (hX.mul_mul_conjTranspose_same V) hle'
    rw [← hD, hC] at h
    refine le_trans (le_of_eq ?_) h
    congr 1
    have e : V * C * Vᴴ * (V * X * Vᴴ) = V * (C * X) * Vᴴ := by
      calc V * C * Vᴴ * (V * X * Vᴴ) = V * C * (Vᴴ * V) * X * Vᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [embChoi_isometry, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [e, Matrix.trace_mul_comm (V * (C * X)), ← Matrix.mul_assoc, embChoi_isometry, Matrix.one_mul]

/-- The square theorem `primalSDPValue_eq_diamondDist` is the case `k = n`, `m₁ = m₂`. -/
theorem primalSDPValue_eq_diamondDist_of_rect [NeZero n] {K₁ K₂ : Fin m → Matrix (Fin n) (Fin n) ℂ}
    (hK₁ : IsKrausChannel K₁) (hK₂ : IsKrausChannel K₂) :
    primalSDPValue K₁ K₂ = diamondDist K₁ K₂ :=
  (isGreatest_rectPrimal (A₁ := K₁) (A₂ := K₂) hK₁ hK₂).csSup_eq

end SKEFTHawking.QuantumNetwork
