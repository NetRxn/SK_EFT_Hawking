/-
The cleaning identity for CSS codes.

Setting. A CSS code on the qubits `ι` is a pair of binary check matrices with
`HX * HZᵀ = 0`. The operators of `X` type that commute with the `Z` checks form
`cycleX = ker HZ`; the trivial ones among them form the row space of `HX`. The
same holds with the two types exchanged. The code has
`k = dim (ker HZ) - dim (rowSpace HX)` logical qubits.

Result. For a set `A` of qubits let `g_X(A)` be the number of independent logical
operators of `X` type supported on `A`, and let `g_Z` be the same number for `Z` type.
Then `g_X(A) + g_Z(Aᶜ) = k` (`CSSCode.logicalXOn_add_logicalZOn_compl`).

This is the CSS form of the cleaning lemma of Bravyi and Terhal (arXiv:0810.1983) in the
counting version of Yoshida and Chuang (arXiv:1002.0085). It is a known result.

The proof is linear algebra over any field (`finrank_cleaning`): vectors supported on `A`
and on `Aᶜ` are orthogonal complements of each other under the dot product, and the
complement of a sum is the intersection of the complements.
-/

import SKEFTHawking.FaultTolerance.BoundedDegreeThreshold

namespace SKEFTHawking.FaultTolerance

open Finset Matrix Module

section Field

variable {K ι : Type*} [Field K]

/-- The vectors that vanish outside `A`. -/
def supportedOn (K : Type*) [Field K] {ι : Type*} (A : Finset ι) : Submodule K (ι → K) where
  carrier := {v | ∀ i, i ∉ A → v i = 0}
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' c v hv i hi := by simp [hv i hi]

/-- Membership in `supportedOn`. -/
theorem mem_supportedOn {A : Finset ι} {v : ι → K} :
    v ∈ supportedOn K A ↔ ∀ i, i ∉ A → v i = 0 := Iff.rfl

/-- Every vector is supported on the whole set. -/
theorem supportedOn_univ [Fintype ι] : supportedOn K (univ : Finset ι) = ⊤ :=
  eq_top_iff.2 fun _ _ i hi => absurd (mem_univ i) hi

/-- Only the zero vector is supported on the empty set. -/
theorem supportedOn_empty : supportedOn K (∅ : Finset ι) = ⊥ :=
  eq_bot_iff.2 fun _ hv => (Submodule.mem_bot K).2 (funext fun i => hv i (notMem_empty i))

variable [Fintype ι]

/-- The vectors orthogonal to all of `W` under the dot product. -/
def dotPerp (W : Submodule K (ι → K)) : Submodule K (ι → K) :=
  LinearMap.BilinForm.orthogonal (dotProductBilin K K) W

/-- Membership in `dotPerp`. -/
theorem mem_dotPerp {W : Submodule K (ι → K)} {v : ι → K} :
    v ∈ dotPerp W ↔ ∀ w ∈ W, w ⬝ᵥ v = 0 := Iff.rfl

/-- A subspace and its complement under the dot product have complementary dimensions. -/
theorem finrank_add_finrank_dotPerp (W : Submodule K (ι → K)) :
    finrank K W + finrank K (dotPerp W) = Fintype.card ι := by
  have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal'
    (B := (dotProductBilin K K : LinearMap.BilinForm K (ι → K))) W
  have hker : LinearMap.ker (dotProductBilin K K : LinearMap.BilinForm K (ι → K)) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun v hv => ?_
    exact dotProduct_eq_zero v fun w => LinearMap.congr_fun hv w
  rw [hker, inf_bot_eq, finrank_bot, add_zero, finrank_fintype_fun_eq_card] at h
  exact h

/-- The complement of a sum is the intersection of the complements. -/
theorem dotPerp_sup (V W : Submodule K (ι → K)) :
    dotPerp (V ⊔ W) = dotPerp V ⊓ dotPerp W := by
  ext v
  simp only [Submodule.mem_inf, mem_dotPerp]
  refine ⟨fun h => ⟨fun w hw => h w (Submodule.mem_sup_left hw),
    fun w hw => h w (Submodule.mem_sup_right hw)⟩, fun h w hw => ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
  rw [add_dotProduct, h.1 a ha, h.2 b hb, add_zero]

/-- The complement of the vectors supported off `A` is the vectors supported on `A`. -/
theorem dotPerp_supportedOn_compl [DecidableEq ι] (A : Finset ι) :
    dotPerp (supportedOn K Aᶜ) = supportedOn K A := by
  ext v
  rw [mem_dotPerp, mem_supportedOn]
  constructor
  · intro h i hi
    have := h (Pi.single i 1) fun j hj => Pi.single_eq_of_ne
      (fun hji => hj (by simpa [hji] using hi)) _
    simpa using this
  · intro h w hw
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ A
    · rw [hw i (by simpa using hi), zero_mul]
    · rw [h i hi, mul_zero]

/-- **Cleaning identity over a field,** for any two subspaces `V` and `W`, written without
subtraction. When `V ≤ W^⊥` it says that the part of `W^⊥` on `A` modulo the part of `V` on `A`,
and the part of `V^⊥` on the complement of `A` modulo the part of `W` there, have dimensions
adding up to `dim W^⊥ - dim V`. -/
theorem finrank_cleaning [DecidableEq ι] (V W : Submodule K (ι → K)) (A : Finset ι) :
    finrank K ↥(dotPerp W ⊓ supportedOn K A) + finrank K ↥(dotPerp V ⊓ supportedOn K Aᶜ)
        + finrank K V =
      finrank K (dotPerp W) + finrank K ↥(V ⊓ supportedOn K A)
        + finrank K ↥(W ⊓ supportedOn K Aᶜ) := by
  have h1 := finrank_add_finrank_dotPerp (W ⊔ supportedOn K Aᶜ)
  have h2 := finrank_add_finrank_dotPerp (V ⊔ supportedOn K A)
  have h3 := finrank_add_finrank_dotPerp (supportedOn K Aᶜ)
  have hA := dotPerp_supportedOn_compl (K := K) Aᶜ
  rw [compl_compl] at hA
  rw [dotPerp_sup, dotPerp_supportedOn_compl] at h1
  rw [dotPerp_sup, hA] at h2
  rw [dotPerp_supportedOn_compl] at h3
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq W (supportedOn K Aᶜ)
  have h5 := Submodule.finrank_sup_add_finrank_inf_eq V (supportedOn K A)
  have h6 := finrank_add_finrank_dotPerp W
  omega

end Field

namespace CSSCode

variable {ρ ρ' ι : Type*} [Fintype ι]

/-- The vectors orthogonal to the rows of `H` are the vectors with zero syndrome. -/
theorem mem_dotPerp_rowSpace {H : Matrix ρ ι (ZMod 2)} {v : ι → ZMod 2} :
    v ∈ dotPerp (rowSpace H) ↔ H *ᵥ v = 0 := by
  rw [mem_dotPerp]
  constructor
  · exact fun h => funext fun r => h (H r) (Submodule.subset_span ⟨r, rfl⟩)
  · intro h w hw
    induction hw using Submodule.span_induction with
    | mem x hx => obtain ⟨r, rfl⟩ := hx; exact congrFun h r
    | zero => exact zero_dotProduct v
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul c x _ hx => rw [smul_dotProduct, hx, smul_zero]

/-- The code with the roles of `X` and `Z` exchanged. -/
def swap (Q : CSSCode ρ ρ' ι) : CSSCode ρ' ρ ι where
  HX := Q.HZ
  HZ := Q.HX
  orthogonal := by
    rw [← transpose_transpose Q.HZ, ← transpose_mul, Q.orthogonal, transpose_zero]

/-- The operators of `X` type that commute with every `Z` check: the kernel of `HZ`. -/
def cycleX (Q : CSSCode ρ ρ' ι) : Submodule (ZMod 2) (ι → ZMod 2) := dotPerp (rowSpace Q.HZ)

/-- The operators of `Z` type that commute with every `X` check: the kernel of `HX`. -/
def cycleZ (Q : CSSCode ρ ρ' ι) : Submodule (ZMod 2) (ι → ZMod 2) := dotPerp (rowSpace Q.HX)

/-- `cycleX` is the kernel of `HZ`. -/
theorem mem_cycleX {Q : CSSCode ρ ρ' ι} {v : ι → ZMod 2} : v ∈ Q.cycleX ↔ Q.HZ *ᵥ v = 0 :=
  mem_dotPerp_rowSpace

/-- `cycleZ` is the kernel of `HX`. -/
theorem mem_cycleZ {Q : CSSCode ρ ρ' ι} {v : ι → ZMod 2} : v ∈ Q.cycleZ ↔ Q.HX *ᵥ v = 0 :=
  mem_dotPerp_rowSpace

/-- The `X` stabilizers commute with the `Z` checks. -/
theorem rowSpace_HX_le (Q : CSSCode ρ ρ' ι) : rowSpace Q.HX ≤ Q.cycleX := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨r, rfl⟩
  refine mem_cycleX.2 (funext fun s => ?_)
  have h := congrFun (congrFun Q.orthogonal r) s
  rw [mul_apply'] at h
  exact (dotProduct_comm _ _).trans h

/-- The `Z` stabilizers commute with the `X` checks. -/
theorem rowSpace_HZ_le (Q : CSSCode ρ ρ' ι) : rowSpace Q.HZ ≤ Q.cycleZ := Q.swap.rowSpace_HX_le

/-- The number `k` of logical qubits, `dim (ker HZ) - dim (rowSpace HX)`. The subtraction
does not truncate, by `rowSpace_HX_le`; see `numLogical_add`. -/
noncomputable def numLogical (Q : CSSCode ρ ρ' ι) : ℕ :=
  finrank (ZMod 2) Q.cycleX - finrank (ZMod 2) (rowSpace Q.HX)

/-- The number of independent logical operators of `X` type supported on `A`. The subtraction
does not truncate; see `logicalXOn_add`. -/
noncomputable def logicalXOn (Q : CSSCode ρ ρ' ι) (A : Finset ι) : ℕ :=
  finrank (ZMod 2) ↥(Q.cycleX ⊓ supportedOn (ZMod 2) A) -
    finrank (ZMod 2) ↥(rowSpace Q.HX ⊓ supportedOn (ZMod 2) A)

/-- The number of independent logical operators of `Z` type supported on `A`. -/
noncomputable def logicalZOn (Q : CSSCode ρ ρ' ι) (A : Finset ι) : ℕ :=
  finrank (ZMod 2) ↥(Q.cycleZ ⊓ supportedOn (ZMod 2) A) -
    finrank (ZMod 2) ↥(rowSpace Q.HZ ⊓ supportedOn (ZMod 2) A)

/-- `logicalXOn` without subtraction. -/
theorem logicalXOn_add (Q : CSSCode ρ ρ' ι) (A : Finset ι) :
    Q.logicalXOn A + finrank (ZMod 2) ↥(rowSpace Q.HX ⊓ supportedOn (ZMod 2) A) =
      finrank (ZMod 2) ↥(Q.cycleX ⊓ supportedOn (ZMod 2) A) :=
  Nat.sub_add_cancel (Submodule.finrank_mono (inf_le_inf_right _ Q.rowSpace_HX_le))

/-- `logicalZOn` without subtraction. -/
theorem logicalZOn_add (Q : CSSCode ρ ρ' ι) (A : Finset ι) :
    Q.logicalZOn A + finrank (ZMod 2) ↥(rowSpace Q.HZ ⊓ supportedOn (ZMod 2) A) =
      finrank (ZMod 2) ↥(Q.cycleZ ⊓ supportedOn (ZMod 2) A) :=
  Q.swap.logicalXOn_add A

/-- `k = n - rank HX - rank HZ`, written without subtraction. -/
theorem numLogical_add (Q : CSSCode ρ ρ' ι) :
    Q.numLogical + finrank (ZMod 2) (rowSpace Q.HX) + finrank (ZMod 2) (rowSpace Q.HZ) =
      Fintype.card ι := by
  have h1 := finrank_add_finrank_dotPerp (rowSpace Q.HZ)
  have h2 := Submodule.finrank_mono Q.rowSpace_HX_le
  unfold numLogical cycleX at *
  omega

/-- Both types of logical operator count the same number of logical qubits. -/
theorem numLogical_swap (Q : CSSCode ρ ρ' ι) : Q.swap.numLogical = Q.numLogical := by
  have h1 := Q.numLogical_add
  have h2 : Q.swap.numLogical + finrank (ZMod 2) (rowSpace Q.HZ) +
      finrank (ZMod 2) (rowSpace Q.HX) = Fintype.card ι := Q.swap.numLogical_add
  omega

/-- **Cleaning identity for CSS codes.** For every set `A` of qubits, the number of independent
logical operators of `X` type on `A` and the number of independent logical operators of `Z`
type on the complement of `A` add up to the number of logical qubits. -/
theorem logicalXOn_add_logicalZOn_compl [DecidableEq ι] (Q : CSSCode ρ ρ' ι) (A : Finset ι) :
    Q.logicalXOn A + Q.logicalZOn Aᶜ = Q.numLogical := by
  have h1 := finrank_cleaning (rowSpace Q.HX) (rowSpace Q.HZ) A
  have h2 := Q.logicalXOn_add A
  have h3 := Q.logicalZOn_add Aᶜ
  unfold numLogical cycleX cycleZ at *
  omega

/-- The `[[4,2,2]]` code: one check `XXXX` and one check `ZZZZ`. -/
def fourTwoTwo : CSSCode (Fin 1) (Fin 1) (Fin 4) where
  HX := fun _ _ => 1
  HZ := fun _ _ => 1
  orthogonal := by decide

/-- The row space of the `[[4,2,2]]` code is spanned by the all-ones vector. -/
theorem rowSpace_fourTwoTwo :
    rowSpace fourTwoTwo.HX = Submodule.span (ZMod 2) {fun _ => 1} := by
  unfold rowSpace; congr 1; ext v; simp [fourTwoTwo]

/-- The row space of one nonzero row has dimension one. -/
theorem finrank_rowSpace_fourTwoTwo :
    finrank (ZMod 2) (rowSpace fourTwoTwo.HX) = 1 := by
  rw [rowSpace_fourTwoTwo, finrank_span_singleton fun h0 => one_ne_zero (congrFun h0 0)]

/-- The `[[4,2,2]]` code has two logical qubits. -/
theorem numLogical_fourTwoTwo : fourTwoTwo.numLogical = 2 := by
  have h := fourTwoTwo.numLogical_add
  have h1 := finrank_rowSpace_fourTwoTwo
  have h2 : finrank (ZMod 2) (rowSpace fourTwoTwo.HZ) = 1 := h1
  rw [h1, h2, Fintype.card_fin] at h
  omega

/-- A nonzero even vector on a proper subset of the four qubits is a nontrivial logical
operator. -/
theorem one_le_logicalXOn_fourTwoTwo {A : Finset (Fin 4)} {i : Fin 4} (hi : i ∉ A)
    {v : Fin 4 → ZMod 2} (hv : fourTwoTwo.HZ *ᵥ v = 0) (hA : ∀ j, j ∉ A → v j = 0)
    (hv0 : v ≠ 0) : 1 ≤ fourTwoTwo.logicalXOn A := by
  have hB : rowSpace fourTwoTwo.HX ⊓ supportedOn (ZMod 2) A = ⊥ := by
    refine eq_bot_iff.2 fun w hw => ?_
    obtain ⟨hw1, hw2⟩ := Submodule.mem_inf.1 hw
    rw [rowSpace_fourTwoTwo] at hw1
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw1
    have hc : c = 0 := by simpa using hw2 i hi
    simp [hc]
  have h := fourTwoTwo.logicalXOn_add A
  rw [hB, finrank_bot, add_zero] at h
  rw [h, Submodule.one_le_finrank_iff]
  exact (Submodule.ne_bot_iff _).2 ⟨v, ⟨mem_cycleX.2 hv, hA⟩, hv0⟩

/-- Two qubits of the `[[4,2,2]]` code carry one independent logical operator of `X` type, and
the other two carry one of `Z` type: the identity reads `1 + 1 = 2`. -/
theorem logicalOn_pair_fourTwoTwo :
    fourTwoTwo.logicalXOn {0, 1} = 1 ∧ fourTwoTwo.logicalZOn {0, 1}ᶜ = 1 := by
  have hx : 1 ≤ fourTwoTwo.logicalXOn {0, 1} :=
    one_le_logicalXOn_fourTwoTwo (i := 2) (v := ![1, 1, 0, 0]) (by decide) (by decide)
      (by decide) (by decide)
  have hz : 1 ≤ fourTwoTwo.logicalZOn {0, 1}ᶜ :=
    one_le_logicalXOn_fourTwoTwo (i := 0) (v := ![0, 0, 1, 1]) (by decide) (by decide)
      (by decide) (by decide)
  have h := fourTwoTwo.logicalXOn_add_logicalZOn_compl {0, 1}
  rw [numLogical_fourTwoTwo] at h
  omega

end CSSCode

end SKEFTHawking.FaultTolerance
