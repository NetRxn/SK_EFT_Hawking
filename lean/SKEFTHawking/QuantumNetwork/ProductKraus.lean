import SKEFTHawking.QuantumNetwork.NCopyRateBound
import SKEFTHawking.QuantumNetwork.NegativityGeneral

/-!
# Maps with product Kraus operators and the log-negativity

Two parties hold systems `A` and `B`. This file treats the maps
`ρ ↦ ∑ₖ (Kₖ ⊗ Lₖ) ρ (Kₖ ⊗ Lₖ)ᴴ` with `∑ₖ (Kₖ ⊗ Lₖ)ᴴ (Kₖ ⊗ Lₖ) = 1`. The operators are rectangular,
so input and output systems may have different sizes.

**What the class covers.** In the literature these maps are called separable operations. They are
closed under composition (`IsProductKrausMap.comp`) and contain the channels of one party
(`isProductKrausMap_localA`, `isProductKrausMap_localB`) and the channels of one party chosen by a
message from the other (`isProductKrausMap_controlledB`, `isProductKrausMap_controlledA`). A
protocol with local operations and messages in both directions, of any finite number of rounds, is a
finite composition of such steps, so the theorems apply to it. No formal theory of protocols is
needed for this, and none is given here.

**Results.**

* `ptB_conj_kronecker`: the partial transpose turns `K ⊗ L` into `K ⊗ conj L`, and the conjugated
  operators are again trace preserving (`sum_conj_kronecker_eq_one`).
* `IsProductKrausMap.traceNorm_ptB_le`: `‖Λ(ρ)^Γ‖₁ ≤ ‖ρ^Γ‖₁`, and `sum_traceNorm_ptB_outcomes_le`:
  the same for the sum over the recorded outcomes.
* `IsProductKrausMap.overlap_ncopy_le`: on `n` copies the overlap of the output with the maximally
  entangled state of dimension `D` is at most `‖ρ^Γ‖₁ⁿ / D`; `IsProductKrausMap.overlap_rate_le`
  is the same bound as an exponential in `n` for a rate above `E_N(ρ)`.
* `chain_overlap_le`: in a chain of stations with any product Kraus map over all stations, the
  overlap of the end-to-end pair is at most `‖ρᵢ^Γ‖₁ / D` for every link `i`.
  `chain_logb_le_inf` is the minimum over the links for a perfect output.

The results are known: G. Vidal and R. F. Werner, Phys. Rev. A 65, 032314 (2002).

Invariants: kernel-pure `{propext, Classical.choice, Quot.sound}`; no project-local axioms.
-/

namespace SKEFTHawking.QuantumNetwork

open Matrix
open scoped ComplexOrder Kronecker

/-! ## Trace norm under rectangular Kraus operators -/

section Rect

variable {I J κ : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype κ]

/-- The trace norm of a difference of positive matrices is at most the sum of their traces. -/
theorem traceNorm_sub_le_of_posSemidef {P N : Matrix I I ℂ} (hP : P.PosSemidef)
    (hN : N.PosSemidef) : traceNorm (P - N) ≤ P.trace.re + N.trace.re := by
  have h := traceNorm_triangle P (-N)
  rwa [← sub_eq_add_neg, traceNorm_neg, traceNorm_posSemidef hP, traceNorm_posSemidef hN] at h

omit [DecidableEq J] in
/-- A trace-preserving family of rectangular operators preserves the trace. -/
theorem sum_trace_conj_eq {K : κ → Matrix J I ℂ} (hK : ∑ k, (K k)ᴴ * K k = 1)
    (X : Matrix I I ℂ) : ∑ k, (K k * X * (K k)ᴴ).trace = X.trace := by
  calc ∑ k, (K k * X * (K k)ᴴ).trace = ∑ k, ((K k)ᴴ * K k * X).trace :=
        Finset.sum_congr rfl fun k _ => Matrix.trace_mul_cycle _ _ _
    _ = X.trace := by rw [← Matrix.trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul]

/-- **Trace norm with recorded outcomes:** `∑ₖ ‖Kₖ X Kₖᴴ‖₁ ≤ ‖X‖₁` for Hermitian `X` and a
trace-preserving family of rectangular operators. -/
theorem sum_traceNorm_conj_le {K : κ → Matrix J I ℂ} (hK : ∑ k, (K k)ᴴ * K k = 1)
    {X : Matrix I I ℂ} (hX : X.IsHermitian) :
    ∑ k, traceNorm (K k * X * (K k)ᴴ) ≤ traceNorm X := by
  have h1 : ∀ k, traceNorm (K k * X * (K k)ᴴ) ≤
      (K k * posPart hX * (K k)ᴴ).trace.re + (K k * negPart hX * (K k)ᴴ).trace.re := by
    intro k
    have h2 : K k * X * (K k)ᴴ = K k * posPart hX * (K k)ᴴ - K k * negPart hX * (K k)ᴴ := by
      conv_lhs => rw [self_eq_posPart_sub_negPart hX]
      rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [h2]
    exact traceNorm_sub_le_of_posSemidef ((posPart_posSemidef hX).mul_mul_conjTranspose_same _)
      ((negPart_posSemidef hX).mul_mul_conjTranspose_same _)
  refine (Finset.sum_le_sum fun k _ => h1 k).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Complex.re_sum, ← Complex.re_sum, sum_trace_conj_eq hK,
    sum_trace_conj_eq hK, traceNorm_hermitian_eq_pos_add_neg hX]

/-- **Trace norm under a rectangular channel:** `‖∑ₖ Kₖ X Kₖᴴ‖₁ ≤ ‖X‖₁` for Hermitian `X`. This is
`traceNorm_krausMap_le` for operators between spaces of different dimension. -/
theorem traceNorm_sum_conj_le {K : κ → Matrix J I ℂ} (hK : ∑ k, (K k)ᴴ * K k = 1)
    {X : Matrix I I ℂ} (hX : X.IsHermitian) :
    traceNorm (∑ k, K k * X * (K k)ᴴ) ≤ traceNorm X :=
  (traceNorm_sum_le _ _).trans (sum_traceNorm_conj_le hK hX)

omit [DecidableEq I] [DecidableEq J] [Fintype J] in
/-- Entries of `K X Kᴴ` as one sum over pairs of indices. -/
theorem conj_apply_eq_sum (K : Matrix J I ℂ) (X : Matrix I I ℂ) (p q : J) :
    (K * X * Kᴴ) p q = ∑ r : I × I, K p r.1 * X r.1 r.2 * star (K q r.2) := by
  rw [Fintype.sum_prod_type_right, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul, Matrix.conjTranspose_apply]

end Rect

/-! ## Product Kraus operators -/

section Product

variable {A B A' B' A'' B'' κ μ : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B'] [Fintype A''] [DecidableEq A'']
  [Fintype B''] [DecidableEq B''] [Fintype κ] [Fintype μ]

/-- The map `ρ ↦ ∑ₖ (Kₖ ⊗ Lₖ) ρ (Kₖ ⊗ Lₖ)ᴴ`. -/
noncomputable def prodKrausMap (K : κ → Matrix A' A ℂ) (L : κ → Matrix B' B ℂ)
    (ρ : Matrix (A × B) (A × B) ℂ) : Matrix (A' × B') (A' × B') ℂ :=
  ∑ k, (K k ⊗ₖ L k) * ρ * (K k ⊗ₖ L k)ᴴ

/-- `Λ` is a trace-preserving map with product Kraus operators across the cut between the two
parties. -/
def IsProductKrausMap (Λ : Matrix (A × B) (A × B) ℂ → Matrix (A' × B') (A' × B') ℂ) : Prop :=
  ∃ (m : ℕ) (K : Fin m → Matrix A' A ℂ) (L : Fin m → Matrix B' B ℂ),
    ∑ k, (K k ⊗ₖ L k)ᴴ * (K k ⊗ₖ L k) = 1 ∧ Λ = prodKrausMap K L

omit [DecidableEq A'] [DecidableEq B'] in
/-- The Kraus family may be indexed by any finite type. -/
theorem isProductKrausMap_of_fintype {K : κ → Matrix A' A ℂ} {L : κ → Matrix B' B ℂ}
    (h : ∑ k, (K k ⊗ₖ L k)ᴴ * (K k ⊗ₖ L k) = 1) : IsProductKrausMap (prodKrausMap K L) := by
  let e := (Fintype.equivFin κ).symm
  refine ⟨Fintype.card κ, K ∘ e, L ∘ e, ?_, ?_⟩
  · rw [← h]
    exact Equiv.sum_comp e fun k => (K k ⊗ₖ L k)ᴴ * (K k ⊗ₖ L k)
  · funext ρ
    exact (Equiv.sum_comp e fun k => (K k ⊗ₖ L k) * ρ * (K k ⊗ₖ L k)ᴴ).symm

omit [DecidableEq A''] [DecidableEq B''] in
/-- **Closure under composition.** -/
theorem IsProductKrausMap.comp
    {Λ₂ : Matrix (A' × B') (A' × B') ℂ → Matrix (A'' × B'') (A'' × B'') ℂ}
    {Λ₁ : Matrix (A × B) (A × B) ℂ → Matrix (A' × B') (A' × B') ℂ}
    (h₂ : IsProductKrausMap Λ₂) (h₁ : IsProductKrausMap Λ₁) : IsProductKrausMap (Λ₂ ∘ Λ₁) := by
  obtain ⟨m, K, L, hK, rfl⟩ := h₁
  obtain ⟨n, P, Q, hP, rfl⟩ := h₂
  have hm : ∀ q : Fin n × Fin m, (P q.1 * K q.2) ⊗ₖ (Q q.1 * L q.2) =
      (P q.1 ⊗ₖ Q q.1) * (K q.2 ⊗ₖ L q.2) := fun q => Matrix.mul_kronecker_mul _ _ _ _
  have h := isProductKrausMap_of_fintype (κ := Fin n × Fin m) (K := fun q => P q.1 * K q.2)
    (L := fun q => Q q.1 * L q.2) (by
      simp only [hm]
      rw [Fintype.sum_prod_type, Finset.sum_comm, ← hK]
      refine Finset.sum_congr rfl fun k _ => ?_
      calc ∑ j, ((P j ⊗ₖ Q j) * (K k ⊗ₖ L k))ᴴ * ((P j ⊗ₖ Q j) * (K k ⊗ₖ L k))
          = (K k ⊗ₖ L k)ᴴ * (∑ j, (P j ⊗ₖ Q j)ᴴ * (P j ⊗ₖ Q j)) * (K k ⊗ₖ L k) := by
            rw [Matrix.mul_sum, Matrix.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Matrix.conjTranspose_mul]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hP, Matrix.mul_one])
  convert h using 1
  funext ρ
  simp only [Function.comp_apply, prodKrausMap, hm]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.conjTranspose_mul (P j ⊗ₖ Q j)]
  simp only [Matrix.mul_assoc]

/-- The identity has a product Kraus operator. -/
theorem isProductKrausMap_id :
    IsProductKrausMap (id : Matrix (A × B) (A × B) ℂ → Matrix (A × B) (A × B) ℂ) :=
  ⟨1, fun _ => 1, fun _ => 1, by simp, by funext ρ; simp [prodKrausMap]⟩

omit [DecidableEq A'] [DecidableEq B'] in
/-- **Messages from the first party to the second.** The first party applies an instrument with
operators `Kₖ` and announces `k`; the second applies the channel with operators `Lₖⱼ`, which may
depend on `k`. -/
theorem isProductKrausMap_controlledB {K : κ → Matrix A' A ℂ} {L : κ → μ → Matrix B' B ℂ}
    (hK : ∑ k, (K k)ᴴ * K k = 1) (hL : ∀ k, ∑ j, (L k j)ᴴ * L k j = 1) :
    IsProductKrausMap (prodKrausMap (fun q : κ × μ => K q.1) (fun q => L q.1 q.2)) := by
  refine isProductKrausMap_of_fintype ?_
  simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  rw [Fintype.sum_prod_type]
  have h : ∀ k, ∑ j, ((K k)ᴴ * K k) ⊗ₖ ((L k j)ᴴ * L k j) =
      ((K k)ᴴ * K k) ⊗ₖ (1 : Matrix B B ℂ) := by
    intro k
    rw [← hL k]
    ext p q
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
  simp only [h]
  rw [← Matrix.one_kronecker_one, ← hK]
  ext p q
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]

omit [DecidableEq A'] [DecidableEq B'] in
/-- **Messages from the second party to the first.** -/
theorem isProductKrausMap_controlledA {K : κ → μ → Matrix A' A ℂ} {L : κ → Matrix B' B ℂ}
    (hL : ∑ k, (L k)ᴴ * L k = 1) (hK : ∀ k, ∑ j, (K k j)ᴴ * K k j = 1) :
    IsProductKrausMap (prodKrausMap (fun q : κ × μ => K q.1 q.2) (fun q => L q.1)) := by
  refine isProductKrausMap_of_fintype ?_
  simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  rw [Fintype.sum_prod_type]
  have h : ∀ k, ∑ j, ((K k j)ᴴ * K k j) ⊗ₖ ((L k)ᴴ * L k) =
      (1 : Matrix A A ℂ) ⊗ₖ ((L k)ᴴ * L k) := by
    intro k
    rw [← hK k]
    ext p q
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  simp only [h]
  rw [← Matrix.one_kronecker_one, ← hL]
  ext p q
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]

omit [DecidableEq A'] in
/-- A channel of the first party alone. -/
theorem isProductKrausMap_localA {K : κ → Matrix A' A ℂ} (hK : ∑ k, (K k)ᴴ * K k = 1) :
    IsProductKrausMap (prodKrausMap K (fun _ => (1 : Matrix B B ℂ))) := by
  refine isProductKrausMap_of_fintype ?_
  simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
    Matrix.one_mul]
  rw [← Matrix.one_kronecker_one, ← hK]
  ext p q
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]

omit [DecidableEq B'] in
/-- A channel of the second party alone. -/
theorem isProductKrausMap_localB {L : κ → Matrix B' B ℂ} (hL : ∑ k, (L k)ᴴ * L k = 1) :
    IsProductKrausMap (prodKrausMap (fun _ => (1 : Matrix A A ℂ)) L) := by
  refine isProductKrausMap_of_fintype ?_
  simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
    Matrix.one_mul]
  rw [← Matrix.one_kronecker_one, ← hL]
  ext p q
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]

omit [DecidableEq A'] [DecidableEq B'] in
/-- A product Kraus map sends density operators to density operators. -/
theorem IsProductKrausMap.isDensityOperator
    {Λ : Matrix (A × B) (A × B) ℂ → Matrix (A' × B') (A' × B') ℂ} (h : IsProductKrausMap Λ)
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : IsDensityOperator ρ) : IsDensityOperator (Λ ρ) := by
  obtain ⟨m, K, L, hK, rfl⟩ := h
  exact ⟨Matrix.posSemidef_sum _ fun k _ => hρ.1.mul_mul_conjTranspose_same _, by
    rw [prodKrausMap, Matrix.trace_sum, sum_trace_conj_eq hK, hρ.2]⟩

/-! ## Partial transpose -/

omit [DecidableEq A] [DecidableEq B] [Fintype A'] [DecidableEq A'] [Fintype B']
  [DecidableEq B'] in
/-- **The partial transpose and a product operator:**
`((K ⊗ L) ρ (K ⊗ L)ᴴ)^Γ = (K ⊗ conj L) ρ^Γ (K ⊗ conj L)ᴴ`. `ptB_conj_kronOne` is the case
`L = 1`. -/
theorem ptB_conj_kronecker (K : Matrix A' A ℂ) (L : Matrix B' B ℂ)
    (ρ : Matrix (A × B) (A × B) ℂ) :
    ptB ((K ⊗ₖ L) * ρ * (K ⊗ₖ L)ᴴ)
      = (K ⊗ₖ L.map star) * ptB ρ * (K ⊗ₖ L.map star)ᴴ := by
  ext p q
  rw [conj_apply_eq_sum, ptB, Matrix.of_apply, conj_apply_eq_sum]
  refine Fintype.sum_equiv ptBSwap _ _ fun r => ?_
  simp only [ptBSwap, Equiv.coe_fn_mk, ptB, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.map_apply, star_mul', star_star]
  ring

omit [Fintype A] [Fintype B] [DecidableEq A'] [DecidableEq B'] in
/-- **The conjugated operators are trace preserving too:** the sum for `Kₖ ⊗ conj Lₖ` is the
partial transpose of the sum for `Kₖ ⊗ Lₖ`, and `1^Γ = 1`. -/
theorem sum_conj_kronecker_eq_one {K : κ → Matrix A' A ℂ} {L : κ → Matrix B' B ℂ}
    (h : ∑ k, (K k ⊗ₖ L k)ᴴ * (K k ⊗ₖ L k) = 1) :
    ∑ k, (K k ⊗ₖ (L k).map star)ᴴ * (K k ⊗ₖ (L k).map star) = 1 := by
  have h1 : ∀ k, (K k ⊗ₖ (L k).map star)ᴴ * (K k ⊗ₖ (L k).map star) =
      ptB ((K k ⊗ₖ L k)ᴴ * (K k ⊗ₖ L k)) := by
    intro k
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    ext p q
    simp only [ptB, Matrix.of_apply, Matrix.kroneckerMap_apply]
    congr 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, star_star]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [h1]
  rw [← ptB_sum, h]
  ext p q
  simp only [ptB, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
  congr 1
  exact propext ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩

/-- **Monotonicity with recorded outcomes:** for product operators with
`∑ₖ (Kₖ ⊗ Lₖ)ᴴ (Kₖ ⊗ Lₖ) = 1`, the trace norms of the partial transposes of the unnormalized
outputs add up to at most `‖ρ^Γ‖₁`. -/
theorem sum_traceNorm_ptB_outcomes_le {K : κ → Matrix A' A ℂ} {L : κ → Matrix B' B ℂ}
    (h : ∑ k, (K k ⊗ₖ L k)ᴴ * (K k ⊗ₖ L k) = 1) {ρ : Matrix (A × B) (A × B) ℂ}
    (hρ : ρ.IsHermitian) :
    ∑ k, traceNorm (ptB ((K k ⊗ₖ L k) * ρ * (K k ⊗ₖ L k)ᴴ)) ≤ traceNorm (ptB ρ) := by
  simp only [ptB_conj_kronecker]
  exact sum_traceNorm_conj_le (sum_conj_kronecker_eq_one h) (ptB_isHermitian hρ)

/-- **The trace norm of the partial transpose does not increase** under a map with product Kraus
operators (Vidal and Werner 2002). Local operations with messages in both directions are
covered. -/
theorem IsProductKrausMap.traceNorm_ptB_le
    {Λ : Matrix (A × B) (A × B) ℂ → Matrix (A' × B') (A' × B') ℂ} (h : IsProductKrausMap Λ)
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.IsHermitian) :
    traceNorm (ptB (Λ ρ)) ≤ traceNorm (ptB ρ) := by
  obtain ⟨m, K, L, hK, rfl⟩ := h
  rw [prodKrausMap, ptB_sum]
  exact (traceNorm_sum_le _ _).trans (sum_traceNorm_ptB_outcomes_le hK hρ)

/-- The partial transpose of a density operator has trace norm at least `1`. -/
theorem one_le_traceNorm_ptB {ρ : Matrix (A × B) (A × B) ℂ} (hρ : IsDensityOperator ρ) :
    1 ≤ traceNorm (ptB ρ) := by
  have h := traceNorm_ge_abs_re_trace (ptB_isHermitian hρ.1.isHermitian)
  have h1 : (ptB ρ).trace = 1 := by
    rw [← hρ.2]
    simp only [Matrix.trace, Matrix.diag_apply, ptB, Matrix.of_apply, Prod.mk.eta]
  rwa [h1, Complex.one_re, abs_one] at h

/-- **The log-negativity does not increase** under a map with product Kraus operators:
`E_N(Λ(ρ)) ≤ E_N(ρ)` for every density operator `ρ`. -/
theorem IsProductKrausMap.logNegB_le
    {Λ : Matrix (A × B) (A × B) ℂ → Matrix (A' × B') (A' × B') ℂ} (h : IsProductKrausMap Λ)
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : IsDensityOperator ρ) :
    logNegB (Λ ρ) ≤ logNegB ρ :=
  Real.logb_le_logb_of_le (by norm_num)
    (zero_lt_one.trans_le (one_le_traceNorm_ptB (h.isDensityOperator hρ)))
    (h.traceNorm_ptB_le hρ.1.isHermitian)

end Product

/-! ## Overlap with a maximally entangled state -/

section Overlap

variable {A B : Type*} [Fintype A] [Fintype B]

/-- `tr(X^Γ Y^Γ) = tr(X Y)`. -/
theorem trace_ptB_mul_ptB (X Y : Matrix (A × B) (A × B) ℂ) :
    (ptB X * ptB Y).trace = (X * Y).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ptB, Matrix.of_apply]
  rw [← Finset.sum_product', ← Finset.sum_product']
  exact Fintype.sum_equiv ptBSwap _ _ fun r => rfl

variable {D dA dB : ℕ}

private theorem re_trace_mul_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    {P Q : Matrix I I ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ (P * Q).trace.re := by
  have h1 : Q = psdSqrt hQ * (psdSqrt hQ)ᴴ := by
    rw [(psdSqrt_isHermitian hQ).eq, psdSqrt_mul_self hQ]
  have h2 := hP.conjTranspose_mul_mul_same (psdSqrt hQ)
  rw [h1, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (Complex.nonneg_iff.1 h2.trace_nonneg).1

/-- `Re tr(SWAP X) ≤ ‖X‖₁` for Hermitian `X`, since `1 - SWAP` and `1 + SWAP` are positive. -/
theorem re_trace_swapMat_mul_le {X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ}
    (hX : X.IsHermitian) : (swapMat D * X).trace.re ≤ traceNorm X := by
  have hs : ∀ ε : ℂ, ε * ε = 1 → star ε = ε → (1 + ε • swapMat D).PosSemidef := by
    intro ε h1 h2
    have h3 : 1 + ε • swapMat D = (2⁻¹ : ℂ) • ((1 + ε • swapMat D)ᴴ * (1 + ε • swapMat D)) := by
      have h4 : (1 + ε • swapMat D)ᴴ = 1 + ε • swapMat D := by
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
          swapMat_isHermitian, h2]
      have h5 : ε • swapMat D * ε • swapMat D = 1 := by
        rw [smul_mul_smul, h1, swapMat_mul_self, one_smul]
      rw [h4, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, h5, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul]
      module
    rw [h3]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (by
      rw [Complex.nonneg_iff]; norm_num)
  have hp := re_trace_mul_nonneg (hs (-1) (by ring) (by simp)) (posPart_posSemidef hX)
  have hn := re_trace_mul_nonneg (hs 1 (by ring) (by simp)) (negPart_posSemidef hX)
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
    Complex.add_re, smul_eq_mul, neg_mul, one_mul, Complex.neg_re] at hp hn
  rw [traceNorm_hermitian_eq_pos_add_neg hX]
  have h : (swapMat D * X).trace.re =
      (swapMat D * posPart hX).trace.re - (swapMat D * negPart hX).trace.re := by
    conv_lhs => rw [self_eq_posPart_sub_negPart hX]
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  rw [h]
  linarith

/-- **Overlap with the maximally entangled state:** `⟨Φ_D|ω|Φ_D⟩ ≤ ‖ω^Γ‖₁ / D`. -/
theorem overlap_maxEntState_le {ω : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ}
    (hω : ω.IsHermitian) : (maxEntState D * ω).trace.re ≤ traceNorm (ptB ω) / D := by
  rw [← trace_ptB_mul_ptB, ptB_maxEntState, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (re_trace_swapMat_mul_le (ptB_isHermitian hω)) (by positivity)

/-- The grouped `n`-copy state of a density operator is a density operator. -/
theorem isDensityOperator_ncopy {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hρ : IsDensityOperator ρ) : ∀ n, IsDensityOperator (ncopy ρ n)
  | 0 => ⟨Matrix.PosSemidef.one, by
      have hc : Fintype.card (KronIdx (Fin dA) 0 × KronIdx (Fin dB) 0) = 1 := rfl
      change (1 : Matrix (KronIdx (Fin dA) 0 × KronIdx (Fin dB) 0) _ ℂ).trace = 1
      rw [Matrix.trace_one, hc, Nat.cast_one]⟩
  | n + 1 => by
      have ih := isDensityOperator_ncopy hρ n
      refine ⟨(hρ.1.kronecker ih.1).submatrix _, ?_⟩
      change ((ρ ⊗ₖ ncopy ρ n).submatrix regroupBip.symm regroupBip.symm).trace = 1
      have h : ((ρ ⊗ₖ ncopy ρ n).submatrix regroupBip.symm regroupBip.symm).trace =
          (ρ ⊗ₖ ncopy ρ n).trace :=
        Equiv.sum_comp regroupBip.symm fun p => (ρ ⊗ₖ ncopy ρ n) p p
      rw [h, Matrix.trace_kronecker, hρ.2, ih.2, one_mul]

/-- **Fidelity bound for `n` copies.** Whatever map with product Kraus operators is applied to `n`
copies of `ρ`, the overlap of its output with the maximally entangled state of dimension `D` is at
most `‖ρ^Γ‖₁ⁿ / D`. -/
theorem IsProductKrausMap.overlap_ncopy_le {n : ℕ}
    {Λ : Matrix (KronIdx (Fin dA) n × KronIdx (Fin dB) n)
      (KronIdx (Fin dA) n × KronIdx (Fin dB) n) ℂ → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ}
    (h : IsProductKrausMap Λ) {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hρ : IsDensityOperator ρ) :
    (maxEntState D * Λ (ncopy ρ n)).trace.re ≤ traceNorm (ptB ρ) ^ n / D := by
  have hn := isDensityOperator_ncopy hρ n
  rw [← traceNorm_ptB_ncopy]
  exact (overlap_maxEntState_le (h.isDensityOperator hn).1.isHermitian).trans
    (div_le_div_of_nonneg_right (h.traceNorm_ptB_le hn.1.isHermitian) (Nat.cast_nonneg D))

/-- **Exponential decrease above the log-negativity.** If the output dimension is at least
`2^(n R)`, the overlap with the maximally entangled state is at most `2^(-n (R - E_N(ρ)))`. It tends
to zero with `n` for every rate `R > E_N(ρ)`. -/
theorem IsProductKrausMap.overlap_rate_le {n : ℕ}
    {Λ : Matrix (KronIdx (Fin dA) n × KronIdx (Fin dB) n)
      (KronIdx (Fin dA) n × KronIdx (Fin dB) n) ℂ → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ}
    (h : IsProductKrausMap Λ) {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hρ : IsDensityOperator ρ) {R : ℝ} (hD : (2 : ℝ) ^ (n * R) ≤ D) :
    (maxEntState D * Λ (ncopy ρ n)).trace.re ≤ (2 : ℝ) ^ (-(n * (R - logNegB ρ))) := by
  have h0 : 0 < traceNorm (ptB ρ) := zero_lt_one.trans_le (one_le_traceNorm_ptB hρ)
  have h1 : (2 : ℝ) ^ (n * logNegB ρ) = traceNorm (ptB ρ) ^ n := by
    rw [mul_comm, Real.rpow_mul (by norm_num), logNegB,
      Real.rpow_logb (by norm_num) (by norm_num) h0, Real.rpow_natCast]
  calc _ ≤ traceNorm (ptB ρ) ^ n / D := h.overlap_ncopy_le hρ
    _ ≤ traceNorm (ptB ρ) ^ n / (2 : ℝ) ^ (n * R) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hD
    _ = _ := by
        rw [← h1, ← Real.rpow_sub (by norm_num)]
        congr 1
        ring

/-- **Perfect output:** if `n` copies of `ρ` are converted to the maximally entangled state of
dimension `D`, then `log₂ D ≤ n E_N(ρ)`. For a map of one party alone see
`logNegB_ncopy_localKraus_le`. -/
theorem IsProductKrausMap.logb_le_of_ncopy {n : ℕ} (hD : D ≠ 0)
    {Λ : Matrix (KronIdx (Fin dA) n × KronIdx (Fin dB) n)
      (KronIdx (Fin dA) n × KronIdx (Fin dB) n) ℂ → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ}
    (h : IsProductKrausMap Λ) {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hρ : IsDensityOperator ρ) (hout : Λ (ncopy ρ n) = maxEntState D) :
    Real.logb 2 D ≤ n * logNegB ρ := by
  rw [← logNegB_maxEntState hD, ← hout, ← logNegB_ncopy]
  exact h.logNegB_le (isDensityOperator_ncopy hρ n)

end Overlap

/-! ## Chains of stations -/

section Chain

variable {m : ℕ} {S : Fin (m + 1) × Bool → Type*} [∀ q, Fintype (S q)] [∀ q, DecidableEq (S q)]

/-- The joint state of the `m + 1` links of a chain. Link `i` is shared by two neighbouring
stations: `S (i, false)` is its left half and `S (i, true)` its right half. -/
def chainState (ρ : ∀ i, Matrix (S (i, false) × S (i, true)) (S (i, false) × S (i, true)) ℂ) :
    Matrix (∀ q, S q) (∀ q, S q) ℂ :=
  Matrix.of fun x y => ∏ i, ρ i (x (i, false), x (i, true)) (y (i, false), y (i, true))

/-- A product operator over the stations of a chain. The first station holds the left half of
link `0` and applies `F`, the last station holds the right half of the last link and applies `G`.
The station between link `j` and link `j + 1` holds one half of each and applies the row vector
`V j`: its system is measured or discarded, and the outcome is part of the Kraus index. -/
def stationKraus {A' B' : Type*} (F : Matrix A' (S (0, false)) ℂ)
    (V : ∀ j : Fin m, S (j.castSucc, true) → S (j.succ, false) → ℂ)
    (G : Matrix B' (S (Fin.last m, true)) ℂ) : Matrix (A' × B') (∀ q, S q) ℂ :=
  Matrix.of fun p x => F p.1 (x (0, false)) *
    (∏ j, V j (x (j.castSucc, true)) (x (j.succ, false))) * G p.2 (x (Fin.last m, true))

/-- Grouping the two halves of every link. -/
private def pairEquiv : (∀ q, S q) ≃ ∀ i, S (i, false) × S (i, true) where
  toFun x i := (x (i, false), x (i, true))
  invFun u q := match q with
    | (i, false) => (u i).1
    | (i, true) => (u i).2
  left_inv x := by
    funext ⟨i, b⟩
    cases b <;> rfl
  right_inv u := rfl

omit [∀ q, DecidableEq (S q)] in
private theorem trace_chainState
    (ρ : ∀ i, Matrix (S (i, false) × S (i, true)) (S (i, false) × S (i, true)) ℂ) :
    (chainState ρ).trace = ∏ i, (ρ i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Fintype.sum_equiv pairEquiv _ _ fun x => rfl

private theorem chainState_posSemidef
    {ρ : ∀ i, Matrix (S (i, false) × S (i, true)) (S (i, false) × S (i, true)) ℂ}
    (h : ∀ i, (ρ i).PosSemidef) : (chainState ρ).PosSemidef := by
  let M : Matrix (∀ q, S q) (∀ i, S (i, false) × S (i, true)) ℂ :=
    Matrix.of fun x u => ∏ i, psdSqrt (h i) (x (i, false), x (i, true)) (u i)
  have hM : chainState ρ = M * Mᴴ := by
    ext x y
    simp only [chainState, M, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      star_prod, ← Finset.prod_mul_distrib]
    have h2 : ∀ i, ρ i (x (i, false), x (i, true)) (y (i, false), y (i, true)) =
        ∑ u, psdSqrt (h i) (x (i, false), x (i, true)) u *
          star (psdSqrt (h i) (y (i, false), y (i, true)) u) := by
      intro i
      have h1 : ρ i = psdSqrt (h i) * (psdSqrt (h i))ᴴ := by
        rw [(psdSqrt_isHermitian (h i)).eq, psdSqrt_mul_self (h i)]
      exact (congrFun (congrFun h1 _) _).trans (Matrix.mul_apply ..)
    rw [Finset.prod_congr rfl fun i _ => h2 i, Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [hM]
  exact Matrix.posSemidef_self_mul_conjTranspose M

/-- If all factors but one are density operators, the trace norm of the product is at most that of
the remaining factor. -/
private theorem traceNorm_chainState_le
    {τ : ∀ i, Matrix (S (i, false) × S (i, true)) (S (i, false) × S (i, true)) ℂ}
    (i : Fin (m + 1)) (hi : (τ i).IsHermitian) (h : ∀ j, j ≠ i → IsDensityOperator (τ j)) :
    traceNorm (chainState τ) ≤ traceNorm (τ i) := by
  have hup : ∀ (X : Matrix (S (i, false) × S (i, true)) (S (i, false) × S (i, true)) ℂ) (x y),
      chainState (Function.update τ i X) x y =
        X (x (i, false), x (i, true)) (y (i, false), y (i, true)) *
          ∏ j ∈ Finset.univ.erase i,
            τ j (x (j, false), x (j, true)) (y (j, false), y (j, true)) := by
    intro X x y
    rw [chainState, Matrix.of_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hsub : chainState τ = chainState (Function.update τ i (posPart hi)) -
      chainState (Function.update τ i (negPart hi)) := by
    have h0 : chainState τ = chainState (Function.update τ i (τ i)) := by
      rw [Function.update_eq_self]
    rw [h0]
    ext x y
    rw [Matrix.sub_apply, hup, hup, hup, ← sub_mul, ← Matrix.sub_apply,
      ← self_eq_posPart_sub_negPart hi]
  have hpsd : ∀ X : Matrix (S (i, false) × S (i, true)) (S (i, false) × S (i, true)) ℂ,
      X.PosSemidef → (chainState (Function.update τ i X)).PosSemidef := by
    intro X hX
    refine chainState_posSemidef fun j => ?_
    by_cases hj : j = i
    · subst hj
      rwa [Function.update_self]
    · rw [Function.update_of_ne hj]
      exact (h j hj).1
  have htr : ∀ X : Matrix (S (i, false) × S (i, true)) (S (i, false) × S (i, true)) ℂ,
      (chainState (Function.update τ i X)).trace = X.trace := by
    intro X
    rw [trace_chainState, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self,
      Finset.prod_eq_one, mul_one]
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), (h j (Finset.ne_of_mem_erase hj)).2]
  rw [hsub, traceNorm_hermitian_eq_pos_add_neg hi, ← htr (posPart hi), ← htr (negPart hi)]
  exact traceNorm_sub_le_of_posSemidef (hpsd _ (posPart_posSemidef hi))
    (hpsd _ (negPart_posSemidef hi))

/-- The coordinates on the left of the cut through link `i`: all earlier links and the left half of
link `i`. -/
private def leftOf (i : Fin (m + 1)) (q : Fin (m + 1) × Bool) : Prop :=
  q.1 < i ∨ q.1 = i ∧ q.2 = false

private instance (i : Fin (m + 1)) : DecidablePred (leftOf i) := fun q =>
  inferInstanceAs (Decidable (q.1 < i ∨ q.1 = i ∧ q.2 = false))

private theorem leftOf_castSucc_iff (i : Fin (m + 1)) (j : Fin m) :
    leftOf i (j.castSucc, true) ↔ leftOf i (j.succ, false) := by
  simp only [leftOf, Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  simp
  omega

omit [∀ q, Fintype (S q)] [∀ q, DecidableEq (S q)] in
/-- Across the cut through link `i` a chain operator is a product. -/
private theorem exists_stationKraus_eq {A' B' : Type*} (i : Fin (m + 1))
    (F : Matrix A' (S (0, false)) ℂ) (V : ∀ j : Fin m, S (j.castSucc, true) → S (j.succ, false) → ℂ)
    (G : Matrix B' (S (Fin.last m, true)) ℂ) :
    ∃ (P : Matrix A' (∀ q : {q // leftOf i q}, S q) ℂ)
      (Q : Matrix B' (∀ q : {q // ¬ leftOf i q}, S q) ℂ),
      stationKraus F V G = (P ⊗ₖ Q).submatrix id (Equiv.piEquivPiSubtypeProd (leftOf i) S) := by
  have h0 : leftOf i (0, false) := by
    rcases (Fin.zero_le i).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, rfl⟩
  have h1 : ¬ leftOf i (Fin.last m, true) := by
    rintro (h | h)
    · exact absurd h (not_lt.2 (Fin.le_last i))
    · exact absurd h.2 (by simp)
  refine ⟨Matrix.of fun a u => F a (u ⟨(0, false), h0⟩) *
      ∏ j : Fin m, if h : leftOf i (j.castSucc, true) then
        V j (u ⟨_, h⟩) (u ⟨_, (leftOf_castSucc_iff i j).1 h⟩) else 1,
    Matrix.of fun b w => (∏ j : Fin m, if h : leftOf i (j.castSucc, true) then 1 else
        V j (w ⟨_, h⟩) (w ⟨_, fun h' => h ((leftOf_castSucc_iff i j).2 h')⟩)) *
      G b (w ⟨(Fin.last m, true), h1⟩), ?_⟩
  ext p x
  simp only [stationKraus, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, id,
    Equiv.piEquivPiSubtypeProd_apply]
  have h2 : ∏ j, V j (x (j.castSucc, true)) (x (j.succ, false)) =
      (∏ j : Fin m, if leftOf i (j.castSucc, true) then
        V j (x (j.castSucc, true)) (x (j.succ, false)) else 1) *
      ∏ j : Fin m, if leftOf i (j.castSucc, true) then 1 else
        V j (x (j.castSucc, true)) (x (j.succ, false)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [h2]
  simp only [dite_eq_ite]
  ring

/-- **Trace norm across any link of a chain.** Let `ω` be the output for the end-to-end pair of a
trace-preserving map whose Kraus operators are products over the stations of the chain. Then
`‖ω^Γ‖₁ ≤ ‖ρᵢ^Γ‖₁` for every link `i`. Cut the chain at link `i`: the operators are products across
the cut, and every other link lies on one side, where it contributes a factor `1`. -/
theorem chain_traceNorm_ptB_le {A' B' κ : Type*} [Fintype A'] [DecidableEq A'] [Fintype B']
    [DecidableEq B'] [Fintype κ]
    {ρ : ∀ i, Matrix (S (i, false) × S (i, true)) (S (i, false) × S (i, true)) ℂ}
    (hρ : ∀ i, IsDensityOperator (ρ i)) {F : κ → Matrix A' (S (0, false)) ℂ}
    {V : κ → ∀ j : Fin m, S (j.castSucc, true) → S (j.succ, false) → ℂ}
    {G : κ → Matrix B' (S (Fin.last m, true)) ℂ}
    (hK : ∑ k, (stationKraus (F k) (V k) (G k))ᴴ * stationKraus (F k) (V k) (G k) = 1)
    (i : Fin (m + 1)) :
    traceNorm (ptB (∑ k, stationKraus (F k) (V k) (G k) * chainState ρ *
      (stationKraus (F k) (V k) (G k))ᴴ)) ≤ traceNorm (ptB (ρ i)) := by
  choose P Q hPQ using fun k => exists_stationKraus_eq i (F k) (V k) (G k)
  set e := Equiv.piEquivPiSubtypeProd (leftOf i) S with he
  set σ := (chainState ρ).submatrix e.symm e.symm with hσ
  have hconj : ∀ k, stationKraus (F k) (V k) (G k) * chainState ρ *
      (stationKraus (F k) (V k) (G k))ᴴ = (P k ⊗ₖ Q k) * σ * (P k ⊗ₖ Q k)ᴴ := by
    intro k
    have h1 : chainState ρ = σ.submatrix e e := by
      rw [hσ, Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id]
    rw [h1, hPQ k, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  have hTP : ∑ k, (P k ⊗ₖ Q k)ᴴ * (P k ⊗ₖ Q k) = 1 := by
    have h1 : ∀ k, (P k ⊗ₖ Q k)ᴴ * (P k ⊗ₖ Q k) =
        ((stationKraus (F k) (V k) (G k))ᴴ * stationKraus (F k) (V k) (G k)).submatrix
          e.symm e.symm := by
      intro k
      rw [hPQ k, Matrix.conjTranspose_submatrix,
        ← Matrix.submatrix_mul _ _ e id e Function.bijective_id, Matrix.submatrix_submatrix,
        Equiv.self_comp_symm, Matrix.submatrix_id_id]
    have h2 : ∑ k, ((stationKraus (F k) (V k) (G k))ᴴ * stationKraus (F k) (V k) (G k)).submatrix
        e.symm e.symm = (1 : Matrix (∀ q, S q) (∀ q, S q) ℂ).submatrix e.symm e.symm := by
      rw [← hK]
      ext p q
      simp only [Matrix.sum_apply, Matrix.submatrix_apply]
    simp only [h1]
    rw [h2, Matrix.submatrix_one_equiv]
  have hσH : σ.IsHermitian :=
    ((chainState_posSemidef fun j => (hρ j).1).submatrix _).isHermitian
  have h1 := (isProductKrausMap_of_fintype hTP).traceNorm_ptB_le hσH
  rw [prodKrausMap] at h1
  simp only [hconj]
  refine h1.trans ?_
  let τ : ∀ j, Matrix (S (j, false) × S (j, true)) (S (j, false) × S (j, true)) ℂ := fun j =>
    if j < i then ρ j else if j = i then ptB (ρ j) else (ρ j)ᵀ
  have hτi : τ i = ptB (ρ i) := by simp [τ]
  have hpt : ptB σ = (chainState τ).submatrix e.symm e.symm := by
    ext p q
    simp only [ptB, hσ, Matrix.of_apply, Matrix.submatrix_apply, chainState]
    refine Finset.prod_congr rfl fun j _ => ?_
    rcases lt_trichotomy j i with h | h | h
    · have h2 : ∀ b, leftOf i (j, b) := fun b => Or.inl h
      simp [τ, h, he, Equiv.piEquivPiSubtypeProd, h2]
    · subst h
      have h2 : leftOf j (j, false) := Or.inr ⟨rfl, rfl⟩
      have h3 : ¬ leftOf j (j, true) := by rintro (h | h) <;> simp at h
      simp [τ, he, Equiv.piEquivPiSubtypeProd, h2, h3, ptB]
    · have h2 : ∀ b, ¬ leftOf i (j, b) := by
        rintro b (h3 | h3)
        · exact absurd h3 (not_lt.2 h.le)
        · exact h.ne' h3.1
      simp [τ, h.not_gt, h.ne', he, Equiv.piEquivPiSubtypeProd, h2]
  rw [hpt, traceNorm_reindex_cross, ← hτi]
  refine traceNorm_chainState_le i (by rw [hτi]; exact ptB_isHermitian (hρ i).1.isHermitian) ?_
  intro j hj
  by_cases h : j < i
  · simpa [τ, h] using hρ j
  · have h2 : τ j = (ρ j)ᵀ := by simp [τ, h, hj]
    rw [h2]
    exact ⟨(hρ j).1.transpose, by rw [Matrix.trace_transpose, (hρ j).2]⟩

/-- **Every link limits the end-to-end pair.** For any trace-preserving map with operators that are
products over all stations (operations and messages among all stations, in any order, are covered),
the overlap of the end-to-end output with the maximally entangled state of dimension `D` is at most
`‖ρᵢ^Γ‖₁ / D` for every link `i`. A link may itself be a number of copies, see
`traceNorm_ptB_ncopy`. -/
theorem chain_overlap_le {D : ℕ} {κ : Type*} [Fintype κ]
    {ρ : ∀ i, Matrix (S (i, false) × S (i, true)) (S (i, false) × S (i, true)) ℂ}
    (hρ : ∀ i, IsDensityOperator (ρ i)) {F : κ → Matrix (Fin D) (S (0, false)) ℂ}
    {V : κ → ∀ j : Fin m, S (j.castSucc, true) → S (j.succ, false) → ℂ}
    {G : κ → Matrix (Fin D) (S (Fin.last m, true)) ℂ}
    (hK : ∑ k, (stationKraus (F k) (V k) (G k))ᴴ * stationKraus (F k) (V k) (G k) = 1)
    (i : Fin (m + 1)) :
    (maxEntState D * ∑ k, stationKraus (F k) (V k) (G k) * chainState ρ *
      (stationKraus (F k) (V k) (G k))ᴴ).trace.re ≤ traceNorm (ptB (ρ i)) / D := by
  have hpsd : (∑ k, stationKraus (F k) (V k) (G k) * chainState ρ *
      (stationKraus (F k) (V k) (G k))ᴴ).PosSemidef :=
    Matrix.posSemidef_sum _ fun k _ =>
      (chainState_posSemidef fun j => (hρ j).1).mul_mul_conjTranspose_same _
  exact (overlap_maxEntState_le hpsd.isHermitian).trans
    (div_le_div_of_nonneg_right (chain_traceNorm_ptB_le hρ hK i) (Nat.cast_nonneg D))

/-- **The weakest link for a perfect output:** if the end-to-end output is the maximally entangled
state of dimension `D`, then `log₂ D` is at most the smallest log-negativity of the links. With
`nᵢ` copies of `ρᵢ` on link `i` the entry of the minimum is `nᵢ E_N(ρᵢ)` (`logNegB_ncopy`). -/
theorem chain_logb_le_inf {D : ℕ} (hD : D ≠ 0) {κ : Type*} [Fintype κ]
    {ρ : ∀ i, Matrix (S (i, false) × S (i, true)) (S (i, false) × S (i, true)) ℂ}
    (hρ : ∀ i, IsDensityOperator (ρ i)) {F : κ → Matrix (Fin D) (S (0, false)) ℂ}
    {V : κ → ∀ j : Fin m, S (j.castSucc, true) → S (j.succ, false) → ℂ}
    {G : κ → Matrix (Fin D) (S (Fin.last m, true)) ℂ}
    (hK : ∑ k, (stationKraus (F k) (V k) (G k))ᴴ * stationKraus (F k) (V k) (G k) = 1)
    (hout : ∑ k, stationKraus (F k) (V k) (G k) * chainState ρ *
      (stationKraus (F k) (V k) (G k))ᴴ = maxEntState D) :
    Real.logb 2 D ≤ Finset.univ.inf' Finset.univ_nonempty fun i => logNegB (ρ i) := by
  refine Finset.le_inf' _ _ fun i _ => ?_
  have h := chain_traceNorm_ptB_le hρ hK i
  have h1 : traceNorm (ptB (maxEntState D)) = D := by
    have hdR : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD
    rw [ptB_maxEntState, traceNorm_smul_nonneg (by positivity), traceNorm_swapMat]
    field_simp
  rw [hout, h1] at h
  exact Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.2 (Nat.pos_of_ne_zero hD)) h

/-- For a Bell-diagonal link the trace norm in the bounds above is explicit:
`‖ρ(p)^Γ‖₁ = 1 + 2 N(p) = ∑ⱼ |μⱼ(p)|` with `μⱼ(p) = pⱼ - ½ yⱼ ∑ᵢ yᵢ pᵢ`. -/
theorem traceNorm_ptB_bellDiagState (p : Fin 4 → ℝ) :
    traceNorm (ptB (bellDiagState p)) = 1 + 2 * negativityBellDiag p ∧
      1 + 2 * negativityBellDiag p = ∑ j, |bellPTeig p j| := by
  have h : 1 + 2 * negativityBellDiag p = ∑ j, |bellPTeig p j| := by
    rw [negativityBellDiag_eq]
    ring
  exact ⟨(traceNorm_pt2_bellDiagState p).trans h.symm, h⟩

end Chain

end SKEFTHawking.QuantumNetwork
