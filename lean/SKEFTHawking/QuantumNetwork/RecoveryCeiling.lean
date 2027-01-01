import SKEFTHawking.QuantumNetwork.GateFidelity
import SKEFTHawking.QuantumNetwork.DiamondBudget
import SKEFTHawking.QuantumNetwork.PauliStringDiamond
import SKEFTHawking.QuantumNetwork.UnitaryDiamond
import SKEFTHawking.QuantumNetwork.FiniteLocalChannelLayer

/-!
# A certificate that bounds the entanglement fidelity after any recovery

The largest entanglement fidelity that a channel can have after a further trace preserving channel
is the value of a semidefinite program. This file proves the easy (weak duality) half in Kraus form
and its product version. The optimal-recovery program and its dual are standard; no priority is
claimed for them.

Conventions: `choiMatrix (krausMap K)` is the unnormalised Choi matrix
`J((a, y), (b, y')) = ∑ₖ Kₖ(y, a) conj Kₖ(y', b)`, with the input (reference) index first and the
output index second. The certificate `σ` sits on the output: `J ≤ 1 ⊗ σ`.

* `entanglementFidelity_composeKraus_comm` : `F_e(L ∘ K) = F_e(K ∘ L)`, because `F_e` depends on
  the Kraus operators only through traces. Hence a ceiling for channels applied afterwards is also
  a ceiling for channels applied before, and for channels applied on both sides
  (`entanglementFidelity_composeKraus_sandwich`). No extra hypothesis is needed.
* `entanglementFidelity_recovery_le` : `J ≤ 1 ⊗ σ` gives `F_e(R ∘ K) ≤ tr σ / d²` for every trace
  preserving `R`. Of `R` only `∑ᵣ Rᵣᴴ Rᵣ = 1` is used, and `K` is any Kraus family.
* `entanglementFidelity_sandwich_le`, `avgGateFidelity_sandwich_le` : the same with channels on
  both sides, for the entanglement fidelity and for the average gate fidelity.
* `independentKraus` : independent noise on `N` sites, with
  `entanglementFidelity_independentKraus` (the entanglement fidelity is the product) and
  `independentKraus_certificate` (the product of certificates is a certificate).

An input-side certificate `J ≤ σ ⊗ 1` is not used here. By the same computation it bounds
`∑ᵣ tr(Rᵣᴴ σᵀ Rᵣ)`, which is `tr σ` for unital families (`∑ᵣ Rᵣ Rᵣᴴ = 1`), not for trace preserving
ones. By cyclicity the output-side certificate already covers channels applied before `K`.

Invariants: kernel-pure `{propext, Classical.choice, Quot.sound}`; no project-local axioms;
no `maxHeartbeats`; no `native_decide`.
-/

namespace SKEFTHawking.QuantumNetwork

open Matrix
open scoped ComplexOrder Kronecker

variable {d a b m : ℕ}

/-! ## Cyclicity of the entanglement fidelity -/

/-- The entanglement fidelity of a composition, as a double sum over the two Kraus families. -/
theorem entanglementFidelity_composeKraus (L : Fin b → Matrix (Fin d) (Fin d) ℂ)
    (K : Fin a → Matrix (Fin d) (Fin d) ℂ) :
    entanglementFidelity (composeKraus L K)
      = (1 / (d : ℝ) ^ 2) * ∑ j, ∑ i, Complex.normSq (L j * K i).trace := by
  unfold entanglementFidelity composeKraus
  rw [finProdFinEquiv.symm.sum_comp
    (fun q : Fin b × Fin a => Complex.normSq (L q.1 * K q.2).trace), Fintype.sum_prod_type]

/-- **The entanglement fidelity does not depend on the order of a composition:**
`F_e(L ∘ K) = F_e(K ∘ L)`. The two channels need not commute. -/
theorem entanglementFidelity_composeKraus_comm (L : Fin b → Matrix (Fin d) (Fin d) ℂ)
    (K : Fin a → Matrix (Fin d) (Fin d) ℂ) :
    entanglementFidelity (composeKraus L K) = entanglementFidelity (composeKraus K L) := by
  rw [entanglementFidelity_composeKraus, entanglementFidelity_composeKraus, Finset.sum_comm]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [Matrix.trace_mul_comm])

/-- **Channels on both sides reduce to one channel afterwards:**
`F_e(B ∘ K ∘ A) = F_e((A ∘ B) ∘ K)`. -/
theorem entanglementFidelity_composeKraus_sandwich (B : Fin b → Matrix (Fin d) (Fin d) ℂ)
    (K : Fin m → Matrix (Fin d) (Fin d) ℂ) (A : Fin a → Matrix (Fin d) (Fin d) ℂ) :
    entanglementFidelity (composeKraus B (composeKraus K A))
      = entanglementFidelity (composeKraus (composeKraus A B) K) := by
  rw [entanglementFidelity_composeKraus, entanglementFidelity_composeKraus]
  congr 1
  simp only [composeKraus]
  symm
  rw [finProdFinEquiv.symm.sum_comp (fun q : Fin a × Fin b =>
      ∑ i : Fin m, Complex.normSq (A q.1 * B q.2 * K i).trace),
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [finProdFinEquiv.symm.sum_comp (fun q : Fin m × Fin a =>
      Complex.normSq (B j * (K q.1 * A q.2)).trace), Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

/-- The entanglement fidelity of a triple composition does not depend on the bracketing. -/
theorem entanglementFidelity_composeKraus_assoc (B : Fin b → Matrix (Fin d) (Fin d) ℂ)
    (K : Fin m → Matrix (Fin d) (Fin d) ℂ) (A : Fin a → Matrix (Fin d) (Fin d) ℂ) :
    entanglementFidelity (composeKraus B (composeKraus K A))
      = entanglementFidelity (composeKraus (composeKraus B K) A) := by
  rw [entanglementFidelity_composeKraus, entanglementFidelity_composeKraus]
  congr 1
  simp only [composeKraus]
  symm
  rw [finProdFinEquiv.symm.sum_comp (fun q : Fin b × Fin m =>
      ∑ i : Fin a, Complex.normSq (B q.1 * K q.2 * A i).trace), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [finProdFinEquiv.symm.sum_comp (fun q : Fin m × Fin a =>
      Complex.normSq (B j * (K q.1 * A q.2)).trace), Fintype.sum_prod_type]
  simp only [Matrix.mul_assoc]

/-- Composing with the identity leaves the entanglement fidelity unchanged. -/
theorem entanglementFidelity_one_composeKraus (K : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    entanglementFidelity (composeKraus (unitaryKraus 1) K) = entanglementFidelity K := by
  rw [entanglementFidelity_composeKraus, Fin.sum_univ_one]
  simp only [unitaryKraus, Matrix.one_mul, entanglementFidelity]

/-! ## The certificate bound -/

/-- `∑ₖ |tr(R Kₖ)|²` is the quadratic form of the Choi matrix at the vectorised adjoint of `R`. -/
theorem sum_normSq_trace_eq_choi (R : Matrix (Fin d) (Fin d) ℂ)
    (K : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    ((∑ k, Complex.normSq (R * K k).trace : ℝ) : ℂ)
      = star (fun p : Fin d × Fin d => star (R p.1 p.2)) ⬝ᵥ
          (choiMatrix (krausMap K) *ᵥ fun p : Fin d × Fin d => star (R p.1 p.2)) := by
  have hJ : ∀ p q : Fin d × Fin d, choiMatrix (krausMap K) p q
      = ∑ k, K k p.2 p.1 * (starRingEnd ℂ) (K k q.2 q.1) := fun p q =>
    choiMatrix_krausMap_apply K p.1 p.2 q.1 q.2
  have ht : ∀ k, (R * K k).trace = ∑ p : Fin d × Fin d, R p.1 p.2 * K k p.2 p.1 := fun k => by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_star, hJ]
  push_cast
  simp only [← Complex.mul_conj, ht, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun k _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [starRingEnd_apply]
  ring

/-- The quadratic form of `1 ⊗ σ` at the vectorised adjoint of `R` is `tr(Rᴴ R σ)`. -/
theorem quadForm_one_kronecker (R σ : Matrix (Fin d) (Fin d) ℂ) :
    star (fun p : Fin d × Fin d => star (R p.1 p.2)) ⬝ᵥ
        (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ σ) *ᵥ fun p : Fin d × Fin d => star (R p.1 p.2))
      = (Rᴴ * R * σ).trace := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_star, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Fintype.sum_prod_type, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-- **Recovery ceiling.** If the Choi matrix of `K` is at most `1 ⊗ σ`, with `σ` on the output,
then `F_e(R ∘ K) ≤ tr σ / d²` for every trace preserving Kraus family `R`. Only
`∑ᵣ Rᵣᴴ Rᵣ = 1` is used about `R`; `K` need not be trace preserving. -/
theorem entanglementFidelity_recovery_le {K : Fin m → Matrix (Fin d) (Fin d) ℂ}
    {σ : Matrix (Fin d) (Fin d) ℂ}
    (hσ : ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ σ - choiMatrix (krausMap K)).PosSemidef)
    {R : Fin b → Matrix (Fin d) (Fin d) ℂ} (hR : IsKrausChannel R) :
    entanglementFidelity (composeKraus R K) ≤ σ.trace.re / (d : ℝ) ^ 2 := by
  have hr : ∀ r, ∑ k, Complex.normSq (R r * K k).trace ≤ ((R r)ᴴ * R r * σ).trace.re := by
    intro r
    have h := hσ.dotProduct_mulVec_nonneg (fun p : Fin d × Fin d => star (R r p.1 p.2))
    rw [Matrix.sub_mulVec, dotProduct_sub, quadForm_one_kronecker,
      ← sum_normSq_trace_eq_choi] at h
    have h' := (Complex.le_def.mp h).1
    rw [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at h'
    linarith
  have hsum : ∑ r, ((R r)ᴴ * R r * σ).trace.re = σ.trace.re := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, show ∑ r, (R r)ᴴ * R r = 1 from hR,
      Matrix.one_mul]
  rw [entanglementFidelity_composeKraus, one_div, ← hsum, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hr r) (by positivity)

/-- **Ceiling with channels on both sides.** Under the same output certificate,
`F_e(B ∘ K ∘ A) ≤ tr σ / d²` for all trace preserving `A` (applied before `K`) and `B` (applied
after). Taking `B` or `A` to be the identity gives the one-sided statements. -/
theorem entanglementFidelity_sandwich_le {K : Fin m → Matrix (Fin d) (Fin d) ℂ}
    {σ : Matrix (Fin d) (Fin d) ℂ}
    (hσ : ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ σ - choiMatrix (krausMap K)).PosSemidef)
    {A : Fin a → Matrix (Fin d) (Fin d) ℂ} (hA : IsKrausChannel A)
    {B : Fin b → Matrix (Fin d) (Fin d) ℂ} (hB : IsKrausChannel B) :
    entanglementFidelity (composeKraus B (composeKraus K A)) ≤ σ.trace.re / (d : ℝ) ^ 2 := by
  rw [entanglementFidelity_composeKraus_sandwich]
  exact entanglementFidelity_recovery_le hσ (isKrausChannel_composeKraus hA hB)

/-- **Average gate fidelity form** of the two-sided ceiling, through `avgGateFidelity_eq`:
`F_avg(B ∘ K ∘ A) ≤ (d · (tr σ / d²) + 1) / (d + 1)`. Here `K` must be trace preserving too. -/
theorem avgGateFidelity_sandwich_le [NeZero d] {K : Fin m → Matrix (Fin d) (Fin d) ℂ}
    (hK : IsKrausChannel K) {σ : Matrix (Fin d) (Fin d) ℂ}
    (hσ : ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ σ - choiMatrix (krausMap K)).PosSemidef)
    {A : Fin a → Matrix (Fin d) (Fin d) ℂ} (hA : IsKrausChannel A)
    {B : Fin b → Matrix (Fin d) (Fin d) ℂ} (hB : IsKrausChannel B) :
    avgGateFidelity (composeKraus B (composeKraus K A))
      ≤ ((d : ℝ) * (σ.trace.re / (d : ℝ) ^ 2) + 1) / ((d : ℝ) + 1) := by
  rw [avgGateFidelity_eq _ (isKrausChannel_composeKraus hB (isKrausChannel_composeKraus hK hA))]
  have h := entanglementFidelity_sandwich_le hσ hA hB
  gcongr

/-! ## Independent noise on several sites -/

variable {N : ℕ} {c : Fin N → ℕ}

/-- The Kraus family of independent noise, `K₀ ⊗ ⋯ ⊗ K_{N−1}`, on `ℂ^(dᴺ)`. The Kraus operators are
the tensor products of one operator per site, numbered by `Fintype.equivFin`, and configurations of
the sites are numbered by `finFunctionFinEquiv`, as for `pauliString`. -/
noncomputable def independentKraus (K : ∀ q : Fin N, Fin (c q) → Matrix (Fin d) (Fin d) ℂ) :
    Fin (Fintype.card (∀ q, Fin (c q))) → Matrix (Fin (d ^ N)) (Fin (d ^ N)) ℂ :=
  fun i => Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv
    (siteTensor fun q => K q ((Fintype.equivFin (∀ q, Fin (c q))).symm i q))

/-- Independent channels on the sites form a channel on the whole register. -/
theorem isKrausChannel_independentKraus {K : ∀ q : Fin N, Fin (c q) → Matrix (Fin d) (Fin d) ℂ}
    (hK : ∀ q, IsKrausChannel (K q)) : IsKrausChannel (independentKraus K) := by
  unfold IsKrausChannel independentKraus
  simp only [reindex_conjTranspose_eq, reindex_mul_eq, siteTensor_conjTranspose, siteTensor_mul]
  rw [(Fintype.equivFin (∀ q, Fin (c q))).symm.sum_comp (fun s : ∀ q, Fin (c q) =>
    Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv
      (siteTensor fun q => (K q (s q))ᴴ * K q (s q)))]
  have h : ∑ s : ∀ q, Fin (c q), siteTensor (fun q => (K q (s q))ᴴ * K q (s q)) = 1 :=
    (FiniteLocalChannelLayer.tensor_sum fun q i => (K q i)ᴴ * K q i).trans
      ((congrArg FiniteLocalChannelLayer.tensor (funext hK)).trans
        FiniteLocalChannelLayer.tensor_one)
  rw [← reindex_one_eq finFunctionFinEquiv, ← h]
  ext x y
  simp only [Matrix.sum_apply, Matrix.reindex_apply, Matrix.submatrix_apply]

/-- **The entanglement fidelity is multiplicative under tensor products:** for independent noise
`F_e(K₀ ⊗ ⋯ ⊗ K_{N−1}) = ∏ F_e(K_q)`. No trace preservation is needed. -/
theorem entanglementFidelity_independentKraus
    (K : ∀ q : Fin N, Fin (c q) → Matrix (Fin d) (Fin d) ℂ) :
    entanglementFidelity (independentKraus K) = ∏ q, entanglementFidelity (K q) := by
  unfold entanglementFidelity independentKraus
  simp only [trace_reindex_eq, trace_siteTensor, map_prod]
  rw [(Fintype.equivFin (∀ q, Fin (c q))).symm.sum_comp (fun s : ∀ q, Fin (c q) =>
    ∏ q, Complex.normSq (K q (s q)).trace), Finset.prod_mul_distrib, Fintype.prod_sum]
  congr 1
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  rw [one_div, one_div, inv_pow, ← pow_mul, ← pow_mul, mul_comm]

/-- The pairs of configurations of `N` sites, as configurations of pairs. -/
private def pairConfig (p : Fin (d ^ N) × Fin (d ^ N)) : Fin N → Fin d × Fin d :=
  fun q => (finFunctionFinEquiv.symm p.1 q, finFunctionFinEquiv.symm p.2 q)

/-- A product of dominated positive matrices is dominated: `0 ≤ A_q ≤ B_q` at every site gives
`⨂ A_q ≤ ⨂ B_q`. Each `B_q` is split as `A_q + (B_q − A_q)` and the product is expanded; all terms
are positive and one of them is `⨂ A_q`. -/
theorem tensor_sub_tensor_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {A B : ∀ i, Matrix (α i) (α i) ℂ}
    (hA : ∀ i, (A i).PosSemidef) (hAB : ∀ i, (B i - A i).PosSemidef) :
    (FiniteLocalChannelLayer.tensor B - FiniteLocalChannelLayer.tensor A).PosSemidef := by
  have hB : FiniteLocalChannelLayer.tensor B
      = ∑ s : ι → Bool,
          FiniteLocalChannelLayer.tensor fun i => if s i then A i else B i - A i := by
    rw [FiniteLocalChannelLayer.tensor_sum (κ := fun _ => Bool)
      (fun i t => if t then A i else B i - A i)]
    congr 1
    funext i
    simp
  rw [hB, ← Finset.add_sum_erase _ _ (Finset.mem_univ fun _ : ι => true)]
  simp only [ite_true, add_sub_cancel_left]
  refine Matrix.posSemidef_sum _ fun s _ => FiniteLocalChannelLayer.tensor_posSemidef _ fun i => ?_
  split_ifs
  exacts [hA i, hAB i]

/-- **Product certificate.** Output certificates `σ_q` for the sites give the output certificate
`⨂ σ_q` for independent noise. -/
theorem independentKraus_certificate {K : ∀ q : Fin N, Fin (c q) → Matrix (Fin d) (Fin d) ℂ}
    {σ : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hσ : ∀ q, ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ σ q - choiMatrix (krausMap (K q))).PosSemidef) :
    ((1 : Matrix (Fin (d ^ N)) (Fin (d ^ N)) ℂ)
        ⊗ₖ Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv (siteTensor σ)
      - choiMatrix (krausMap (independentKraus K))).PosSemidef := by
  have h := (tensor_sub_tensor_posSemidef
    (fun q => choiMatrix_krausMap_posSemidef (K q)) hσ).submatrix
      (pairConfig : Fin (d ^ N) × Fin (d ^ N) → Fin N → Fin d × Fin d)
  have hone : ∀ x y : Fin (d ^ N), (1 : Matrix (Fin (d ^ N)) (Fin (d ^ N)) ℂ) x y
      = ∏ q, (1 : Matrix (Fin d) (Fin d) ℂ) (finFunctionFinEquiv.symm x q)
          (finFunctionFinEquiv.symm y q) := fun x y => by
    have h1 := congrFun (congrFun (siteTensor_one (N := N) (d := d)) (finFunctionFinEquiv.symm x))
      (finFunctionFinEquiv.symm y)
    refine Eq.trans ?_ h1.symm
    simp only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
  convert h using 1
  ext ⟨x, x'⟩ ⟨y, y'⟩
  simp only [Matrix.sub_apply, Matrix.submatrix_apply]
  congr 1
  · simp only [FiniteLocalChannelLayer.tensor, Matrix.kroneckerMap_apply, pairConfig,
      Finset.prod_mul_distrib, Matrix.reindex_apply, Matrix.submatrix_apply, siteTensor,
      Matrix.of_apply]
    congr 1
    exact hone x y
  · simp only [FiniteLocalChannelLayer.tensor, pairConfig, choiMatrix_krausMap_apply,
      Fintype.prod_sum, independentKraus, Matrix.reindex_apply, Matrix.submatrix_apply, siteTensor,
      Matrix.of_apply, map_prod, ← Finset.prod_mul_distrib]
    exact (Fintype.equivFin (∀ q, Fin (c q))).symm.sum_comp (fun s : ∀ q, Fin (c q) =>
      ∏ q, K q (s q) (finFunctionFinEquiv.symm x' q) (finFunctionFinEquiv.symm x q) *
        (starRingEnd ℂ) (K q (s q) (finFunctionFinEquiv.symm y' q) (finFunctionFinEquiv.symm y q)))

/-- An output certificate of a Kraus family is positive semidefinite, so its trace is real. -/
theorem posSemidef_of_certificate [NeZero d] {K : Fin m → Matrix (Fin d) (Fin d) ℂ}
    {σ : Matrix (Fin d) (Fin d) ℂ}
    (hσ : ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ σ - choiMatrix (krausMap K)).PosSemidef) :
    σ.PosSemidef := by
  have h := (hσ.add (choiMatrix_krausMap_posSemidef K)).submatrix fun y : Fin d => ((0 : Fin d), y)
  rw [sub_add_cancel] at h
  convert h using 1
  ext x y
  simp

/-- **Ceiling for independent noise and joint channels.** If every site has an output certificate
`σ_q`, then for all channels `A`, `B` on the whole register, which may act jointly on the sites,
`F_e(B ∘ (K₀ ⊗ ⋯ ⊗ K_{N−1}) ∘ A) ≤ ∏ tr σ_q / d²`. -/
theorem entanglementFidelity_independent_sandwich_le [NeZero d]
    {K : ∀ q : Fin N, Fin (c q) → Matrix (Fin d) (Fin d) ℂ}
    {σ : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hσ : ∀ q, ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ σ q - choiMatrix (krausMap (K q))).PosSemidef)
    {A : Fin a → Matrix (Fin (d ^ N)) (Fin (d ^ N)) ℂ} (hA : IsKrausChannel A)
    {B : Fin b → Matrix (Fin (d ^ N)) (Fin (d ^ N)) ℂ} (hB : IsKrausChannel B) :
    entanglementFidelity (composeKraus B (composeKraus (independentKraus K) A))
      ≤ ∏ q, (σ q).trace.re / (d : ℝ) ^ 2 := by
  refine (entanglementFidelity_sandwich_le (independentKraus_certificate hσ) hA hB).trans_eq ?_
  have hre : ∀ q, (σ q).trace = (((σ q).trace.re : ℝ) : ℂ) := fun q =>
    Complex.ext (by simp) (by
      simpa using ((Complex.le_def.mp (posSemidef_of_certificate (hσ q)).trace_nonneg).2).symm)
  rw [trace_reindex_eq, trace_siteTensor, Finset.prod_congr rfl fun q _ => hre q,
    ← Complex.ofReal_prod, Complex.ofReal_re, Finset.prod_div_distrib]
  congr 1
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  rw [← pow_mul, ← pow_mul, mul_comm]

end SKEFTHawking.QuantumNetwork
