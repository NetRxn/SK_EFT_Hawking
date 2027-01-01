import SKEFTHawking.QuantumNetwork.ProductKraus
import SKEFTHawking.QuantumNetwork.PhyslibConsequences
import SKEFTHawking.QuantumNetwork.TeleportationChannel
import SKEFTHawking.QuantumNetwork.PauliChoiNegativity
import SKEFTHawking.QuantumNetwork.ErasureRateBound
import SKEFTHawking.QuantumNetwork.HashingRates

/-!
# The relative entropy of entanglement as a ceiling for adaptive protocols

`E_R(ρ) = inf D(ρ‖σ)` over separable `σ` is `relEntEntanglement` of `PhyslibConsequences.lean`, in
nats. This file proves the converse bounds for the erasure channel and for Pauli channels, for
protocols with free local operations and messages in both directions between the channel uses.

1. `IsProductKrausMap.relEntEntanglement_le`, `relEntEntanglement_groupedProd_le`: `E_R` does not
   increase under maps with product Kraus operators and is subadditive.
2. `IsTeleportationCovariant.prodKrausMap_gtensor_choiState`: for a channel that commutes with
   teleportation corrections, one use equals a map with product Kraus operators on the state times
   the Choi state `J`. Hence `E_R(after) ≤ E_R(before) + E_R(J)`
   (`relEntEntanglement_channelUse_le`). Pauli channels and the erasure channel have this property
   (`isTeleportationCovariant_pauliKraus`, `isTeleportationCovariant_erasureKraus`).
3. `relEntEntanglement_choiState_pauliKraus_le`: `E_R(J) ≤ ln 2 - h(q)` for a Pauli channel with a
   weight `q`; `relEntEntanglement_choiState_erasureKraus_le`: `E_R(J) ≤ (1 - p) ln 2` for the qubit
   erasure channel. Both by an explicit separable state.
4. `overlap_log_sub_binEntropy_le_relEntEntanglement`: a state with overlap `F` with the maximally
   entangled state of dimension `K` has `E_R ≥ F ln K - h(F)`. In particular a Bell state has the
   value `ln 2` (`relEntEntanglement_bellPair`).
5. `AdaptiveReach` describes the states reached with `n` uses. For them, in bits,
   `F log₂ K ≤ n (1 - H₂(p)) + 1` for depolarizing and dephasing noise of total error probability
   `p` (`AdaptiveReach.depolarizing_le`, `AdaptiveReach.dephasing_le`) and
   `F log₂ K ≤ n (1 - p) + 1` for erasure (`AdaptiveReach.erasure_le`). So a rate with fidelity
   tending to one is at most `HashingRates.ceiling p` or `erasureBound p`
   (`depolarizing_rate_le_ceiling`, `erasure_rate_le_erasureBound`).
6. A Pauli channel in which no weight exceeds `1/2` has a separable Choi state
   (`isSeparable_bellDiagState`), and every rate over it is at most zero
   (`pauli_rate_nonpos`). For depolarizing noise this is the range `p ≥ 1/2`
   (`depolarizing_rate_nonpos`), where `1 - H₂(p)` rises again and is a weak bound.

**Limits.** The bounds are for the generation of entanglement. Secret keys need a further lemma on
private states, and the pure-loss bound needs infinite dimension; neither is treated. That the
ceilings for erasure and dephasing are reached is not proved here. Channels that do not commute with
teleportation corrections, such as amplitude damping, are not covered.

The results are known: C. H. Bennett, D. P. DiVincenzo and J. A. Smolin, Phys. Rev. Lett. 78, 3217
(1997) for erasure; V. Vedral and M. B. Plenio, Phys. Rev. A 57, 1619 (1998) for the relative
entropy of entanglement; S. Pirandola, R. Laurenza, C. Ottaviani and L. Banchi, Nat. Commun. 8,
15043 (2017) for the general method. Data processing and additivity of the relative entropy are
PhysLib's `sandwichedRenyiEntropy_DPI` and `qRelativeEnt_additive`.

Invariants: kernel-pure `{propext, Classical.choice, Quot.sound}`; no project-local axioms.
-/

namespace SKEFTHawking.QuantumNetwork

open Matrix
open scoped ComplexOrder Kronecker

/-! ## Separable states -/

section Separable

variable {A B A' B' ι : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B'] [Fintype ι]

/-- A finite mixture of product states is separable. -/
theorem isSeparable_of_mixture {ρ : MState (A × B)} (p : ι → ℝ) (α : ι → MState A)
    (β : ι → MState B) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (h : ρ.m = ∑ i, (p i : ℂ) • ((α i).m ⊗ₖ (β i).m)) : ρ.IsSeparable := by
  classical
  let f : ι → MState A × MState B := fun i => (α i, β i)
  let S := Finset.univ.image f
  have hf : ∀ i ∈ Finset.univ, f i ∈ S := fun i hi => Finset.mem_image_of_mem f hi
  let w : S → ℝ := fun x => ∑ i with f i = x.1, p i
  have hw1 : ∑ x, w x = 1 := by
    rw [← hs, ← Finset.sum_fiberwise_of_maps_to hf]
    exact Finset.sum_coe_sort S fun x => ∑ i with f i = x, p i
  refine ⟨S, ProbDistribution.mk' w (fun x => Finset.sum_nonneg fun i _ => hp i) hw1, ?_⟩
  refine HermitianMat.ext ?_
  change ρ.m = _
  rw [h, HermitianMat.mat_finset_sum, ← Finset.sum_fiberwise_of_maps_to hf]
  rw [← Finset.sum_coe_sort S fun x => ∑ i with f i = x, (p i : ℂ) • ((α i).m ⊗ₖ (β i).m)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [HermitianMat.mat_smul, HermitianMat.kronecker_mat]
  change _ = (w x) • (x.1.1.m ⊗ₖ x.1.2.m)
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h1 : f i = x.1 := (Finset.mem_filter.1 hi).2
  rw [← h1]
  exact Complex.coe_smul _ _

/-- A separable state is a mixture of product states over a finite index set. -/
theorem exists_mixture_of_isSeparable {ρ : MState (A × B)} (h : ρ.IsSeparable) :
    ∃ (n : ℕ) (p : Fin n → ℝ) (α : Fin n → MState A) (β : Fin n → MState B), (∀ i, 0 ≤ p i) ∧
      ∑ i, p i = 1 ∧ ρ.m = ∑ i, (p i : ℂ) • ((α i).m ⊗ₖ (β i).m) := by
  obtain ⟨S, ps, h⟩ := h
  let e := (Fintype.equivFin S).symm
  refine ⟨Fintype.card S, fun i => ps (e i), fun i => (e i).1.1, fun i => (e i).1.2,
    fun i => (ps (e i)).2.1, ?_, ?_⟩
  · rw [Equiv.sum_comp e fun x => (ps x : ℝ)]
    exact ps.normalized
  · have h1 := congrArg HermitianMat.mat h
    rw [HermitianMat.mat_finset_sum] at h1
    change ρ.m = _ at h1
    rw [h1, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [HermitianMat.mat_smul, HermitianMat.kronecker_mat]
    exact (Complex.coe_smul _ _).symm

private theorem exists_normalized [Nonempty A] {P : Matrix A A ℂ} (hP : P.PosSemidef) :
    ∃ α : MState A, P = ((P.trace.re : ℝ) : ℂ) • α.m := by
  have htr : P.trace = ((P.trace.re : ℝ) : ℂ) := by
    have h := Complex.nonneg_iff.1 hP.trace_nonneg
    exact Complex.ext rfl (by simpa using h.2.symm)
  by_cases h0 : P.trace.re = 0
  · refine ⟨MState.uniform, ?_⟩
    rw [h0, Complex.ofReal_zero, zero_smul]
    exact hP.trace_eq_zero_iff.1 (by rw [htr, h0, Complex.ofReal_zero])
  · have hc : ((P.trace.re : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0
    have h1 : 0 ≤ P.trace.re := (Complex.nonneg_iff.1 hP.trace_nonneg).1
    have hd : IsDensityOperator (((P.trace.re⁻¹ : ℝ) : ℂ) • P) := by
      refine ⟨hP.smul (Complex.zero_le_real.2 (inv_nonneg.2 h1)), ?_⟩
      rw [Matrix.trace_smul, smul_eq_mul]
      nth_rewrite 2 [htr]
      rw [Complex.ofReal_inv, inv_mul_cancel₀ hc]
    refine ⟨toMState _ hd, ?_⟩
    rw [toMState_m, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hc, one_smul]

/-- **A state that is a finite sum of products of positive matrices is separable.** -/
theorem isSeparable_of_sum_kronecker {ρ : MState (A × B)} {P : ι → Matrix A A ℂ}
    {Q : ι → Matrix B B ℂ} (hP : ∀ i, (P i).PosSemidef) (hQ : ∀ i, (Q i).PosSemidef)
    (h : ρ.m = ∑ i, P i ⊗ₖ Q i) : ρ.IsSeparable := by
  have : Nonempty A := ρ.nonempty.map Prod.fst
  have : Nonempty B := ρ.nonempty.map Prod.snd
  choose α hα using fun i => exists_normalized (hP i)
  choose β hβ using fun i => exists_normalized (hQ i)
  have h1 : ρ.m = ∑ i, (((P i).trace.re * (Q i).trace.re : ℝ) : ℂ) •
      ((α i).m ⊗ₖ (β i).m) := by
    rw [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    nth_rewrite 1 [hα i, hβ i]
    rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, Complex.ofReal_mul]
  refine isSeparable_of_mixture (fun i => (P i).trace.re * (Q i).trace.re) α β
    (fun i => mul_nonneg (Complex.nonneg_iff.1 (hP i).trace_nonneg).1
      (Complex.nonneg_iff.1 (hQ i).trace_nonneg).1) ?_ h1
  have h2 := congrArg Matrix.trace h1
  rw [ρ.tr', Matrix.trace_sum] at h2
  simp only [Matrix.trace_smul, Matrix.trace_kronecker, MState.tr', mul_one, smul_eq_mul] at h2
  exact_mod_cast h2.symm

/-- **Maps with product Kraus operators preserve separability.** -/
theorem IsProductKrausMap.isSeparable
    {Λ : Matrix (A × B) (A × B) ℂ → Matrix (A' × B') (A' × B') ℂ} (hΛ : IsProductKrausMap Λ)
    {σ : MState (A × B)} (hσ : σ.IsSeparable) {ω : MState (A' × B')} (hω : ω.m = Λ σ.m) :
    ω.IsSeparable := by
  obtain ⟨n, p, α, β, hp, -, hσ⟩ := exists_mixture_of_isSeparable hσ
  obtain ⟨m, K, L, -, rfl⟩ := hΛ
  refine isSeparable_of_sum_kronecker (ι := Fin m × Fin n)
    (P := fun q => (p q.2 : ℂ) • (K q.1 * (α q.2).m * (K q.1)ᴴ))
    (Q := fun q => L q.1 * (β q.2).m * (L q.1)ᴴ)
    (fun q => ((α q.2).psd.mul_mul_conjTranspose_same _).smul (Complex.zero_le_real.2 (hp q.2)))
    (fun q => (β q.2).psd.mul_mul_conjTranspose_same _) ?_
  rw [hω, hσ, prodKrausMap, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.smul_kronecker]

end Separable

/-! ## Relative entropy under channels -/

section Entropy

variable {I J κ : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype κ]

/-- **Data processing in Kraus form:** the relative entropy does not increase under
`ρ ↦ ∑ₖ Kₖ ρ Kₖᴴ` with rectangular operators and `∑ₖ Kₖᴴ Kₖ = 1`. This is PhysLib's
`sandwichedRenyiEntropy_DPI` at `α = 1`. -/
theorem qRelativeEnt_kraus_le {K : κ → Matrix J I ℂ} (hK : ∑ k, (K k)ᴴ * K k = 1)
    {ρ σ : MState I} {ρ' σ' : MState J} (hρ : ρ'.m = ∑ k, K k * ρ.m * (K k)ᴴ)
    (hσ : σ'.m = ∑ k, K k * σ.m * (K k)ᴴ) : qRelativeEnt ρ' σ' ≤ qRelativeEnt ρ σ := by
  have h1 : ∀ τ : MState I, (CPTPMap.of_kraus_CPTPMap K hK τ).m = ∑ k, K k * τ.m * (K k)ᴴ := by
    intro τ
    rw [CPTPMap.mat_coe_eq_apply_mat]
    change MatrixMap.of_kraus K K τ.m = _
    simp only [MatrixMap.of_kraus, LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
  have h2 : ρ' = CPTPMap.of_kraus_CPTPMap K hK ρ := MState.ext_m (by rw [h1, hρ])
  have h3 : σ' = CPTPMap.of_kraus_CPTPMap K hK σ := MState.ext_m (by rw [h1, hσ])
  rw [h2, h3]
  exact sandwichedRenyiEntropy_DPI le_rfl ρ σ _

/-- A diagonal state is the classical state of its diagonal. -/
private theorem ker_le_iff (p s : ProbDistribution I) :
    (MState.ofClassical s).M.ker ≤ (MState.ofClassical p).M.ker ↔
      ∀ i, (s i : ℝ) = 0 → (p i : ℝ) = 0 := by
  have hm : ∀ (q : ProbDistribution I) (x : EuclideanSpace ℂ I),
      x ∈ (MState.ofClassical q).M.ker ↔ ∀ i, ((q i : ℝ) : ℂ) * x i = 0 := by
    intro q x
    rw [HermitianMat.mem_ker_iff_mulVec_zero, MState.coe_ofClassical, HermitianMat.diagonal_mat]
    rw [funext_iff]
    refine forall_congr' fun i => ?_
    rw [Matrix.mulVec_diagonal]
    rfl
  constructor
  · intro h i hi
    have h1 : EuclideanSpace.single i (1 : ℂ) ∈ (MState.ofClassical s).M.ker := by
      rw [hm]
      intro j
      by_cases hj : j = i
      · subst hj
        rw [hi, Complex.ofReal_zero, zero_mul]
      · simp [hj]
    have h2 := (hm p _).1 (h h1) i
    simpa using h2
  · intro h x hx
    rw [hm] at hx ⊢
    intro i
    rcases mul_eq_zero.1 (hx i) with h1 | h1
    · rw [h i (Complex.ofReal_eq_zero.1 h1), Complex.ofReal_zero, zero_mul]
    · rw [h1, mul_zero]

/-- **The relative entropy of two laws on a finite set,** as diagonal states:
`∑ᵢ pᵢ (ln pᵢ - ln sᵢ)` if `sᵢ = 0` implies `pᵢ = 0`. -/
theorem qRelativeEnt_ofClassical {p s : ProbDistribution I}
    (h : ∀ i, (s i : ℝ) = 0 → (p i : ℝ) = 0) :
    qRelativeEnt (MState.ofClassical p) (MState.ofClassical s) =
      ENNReal.ofReal (∑ i, (p i : ℝ) * (Real.log (p i) - Real.log (s i))) := by
  have h1 := qRelativeEnt_ker ((ker_le_iff p s).2 h)
  have h2 : inner ℝ (MState.ofClassical p).M
      ((MState.ofClassical p).M.log - (MState.ofClassical s).M.log) =
        ∑ i, (p i : ℝ) * (Real.log (p i) - Real.log (s i)) := by
    rw [MState.coe_ofClassical, MState.coe_ofClassical, HermitianMat.log, HermitianMat.log,
      HermitianMat.cfc_diagonal, HermitianMat.cfc_diagonal, HermitianMat.inner_eq_re_trace,
      HermitianMat.mat_sub, HermitianMat.diagonal_mat, HermitianMat.diagonal_mat,
      HermitianMat.diagonal_mat, Matrix.diagonal_sub, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [← Complex.ofReal_sub, ← Complex.ofReal_mul]
  rw [h2] at h1
  have h3 : 0 ≤ ∑ i, (p i : ℝ) * (Real.log (p i) - Real.log (s i)) := by
    have h4 : (0 : EReal) ≤ ((∑ i, (p i : ℝ) * (Real.log (p i) - Real.log (s i)) : ℝ) : EReal) := by
      rw [← h1]
      exact EReal.coe_ennreal_nonneg _
    exact_mod_cast h4
  refine EReal.coe_ennreal_injective ?_
  rw [h1, EReal.coe_ennreal_ofReal, max_eq_left h3]

/-- **Mixtures of the same pure states.** If `ρ = ∑ pᵢ |vᵢ⟩⟨vᵢ|` and `σ = ∑ sᵢ |vᵢ⟩⟨vᵢ|` with unit
vectors `vᵢ`, then `D(ρ‖σ) ≤ ∑ pᵢ (ln pᵢ - ln sᵢ)`: preparing `vᵢ` from the label `i` is a
channel. -/
theorem qRelativeEnt_mixture_le {v : κ → I → ℂ} (hv : ∀ i, ∑ x, star (v i x) * v i x = 1)
    {p s : κ → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hs : ∀ i, 0 ≤ s i)
    (hs1 : ∑ i, s i = 1) (hac : ∀ i, s i = 0 → p i = 0) {ρ σ : MState I}
    (hρ : ρ.m = ∑ i, (p i : ℂ) • Matrix.vecMulVec (v i) (star (v i)))
    (hσ : σ.m = ∑ i, (s i : ℂ) • Matrix.vecMulVec (v i) (star (v i))) :
    qRelativeEnt ρ σ ≤ ENNReal.ofReal (∑ i, p i * (Real.log (p i) - Real.log (s i))) := by
  classical
  let K : κ → Matrix I κ ℂ := fun i => Matrix.of fun x j => if j = i then v i x else 0
  have hK : ∑ i, (K i)ᴴ * K i = 1 := by
    ext a b
    simp only [K, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single a (fun i _ hi => by simp [Ne.symm hi]) (by simp)]
    by_cases hab : a = b
    · subst hab
      simpa using hv a
    · simp [hab, Ne.symm hab]
  have h1 : ∀ (q : κ → ℝ) (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1),
      ∑ i, (q i : ℂ) • Matrix.vecMulVec (v i) (star (v i)) =
        ∑ i, K i * (MState.ofClassical (ProbDistribution.mk' q hq hq1)).m * (K i)ᴴ := by
    intro q hq hq1
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : (MState.ofClassical (ProbDistribution.mk' q hq hq1)).m =
        Matrix.diagonal fun i => (q i : ℂ) := rfl
    rw [h2]
    ext x y
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [K, Matrix.mul_diagonal, Matrix.vecMulVec_apply]
      ring
    · intro j _ hj
      simp [K, hj]
    · simp
  refine (qRelativeEnt_kraus_le hK (hρ.trans (h1 p hp hp1)) (hσ.trans (h1 s hs hs1))).trans ?_
  rw [qRelativeEnt_ofClassical hac]
  exact le_rfl

end Entropy

/-! ## The relative entropy of entanglement: monotone and subadditive -/

section RelEnt

variable {A B A' B' : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']

/-- **The relative entropy of entanglement does not increase** under a map with product Kraus
operators (Vedral and Plenio 1998). -/
theorem IsProductKrausMap.relEntEntanglement_le
    {Λ : Matrix (A × B) (A × B) ℂ → Matrix (A' × B') (A' × B') ℂ} (hΛ : IsProductKrausMap Λ)
    {ρ : MState (A × B)} {ω : MState (A' × B')} (hω : ω.m = Λ ρ.m) :
    relEntEntanglement ω ≤ relEntEntanglement ρ := by
  refine le_iInf₂ fun σ hσ => ?_
  have hd := hΛ.isDensityOperator (ρ := σ.m) ⟨σ.psd, σ.tr'⟩
  refine (relEntEntanglement_le_of_separable
    (hΛ.isSeparable hσ (ω := toMState _ hd) (toMState_m _ hd))).trans ?_
  obtain ⟨m, K, L, hK, rfl⟩ := hΛ
  exact qRelativeEnt_kraus_le hK hω (toMState_m _ hd)

/-- The product of two shared states, grouped by party. Its matrix is `gtensor ρ τ`
(`groupedProd_m`). -/
noncomputable def groupedProd (ρ : MState (A × B)) (τ : MState (A' × B')) :
    MState ((A × A') × (B × B')) :=
  (ρ ⊗ᴹ τ).relabel (Equiv.prodProdProdComm A A' B B')

/-- The matrix of the grouped product. -/
theorem groupedProd_m (ρ : MState (A × B)) (τ : MState (A' × B')) :
    (groupedProd ρ τ).m = gtensor ρ.m τ.m := rfl

/-- The grouped product of separable states is separable. -/
theorem isSeparable_groupedProd {ρ : MState (A × B)} {τ : MState (A' × B')}
    (hρ : ρ.IsSeparable) (hτ : τ.IsSeparable) : (groupedProd ρ τ).IsSeparable := by
  obtain ⟨n, p, α, β, hp, -, hρ⟩ := exists_mixture_of_isSeparable hρ
  obtain ⟨m, q, γ, δ, hq, -, hτ⟩ := exists_mixture_of_isSeparable hτ
  refine isSeparable_of_sum_kronecker (ι := Fin n × Fin m)
    (P := fun r => ((p r.1 * q r.2 : ℝ) : ℂ) • ((α r.1).m ⊗ₖ (γ r.2).m))
    (Q := fun r => (β r.1).m ⊗ₖ (δ r.2).m)
    (fun r => ((α r.1).psd.kronecker (γ r.2).psd).smul
      (Complex.zero_le_real.2 (mul_nonneg (hp _) (hq _))))
    (fun r => (β r.1).psd.kronecker (δ r.2).psd) ?_
  rw [groupedProd_m, hρ, hτ]
  ext ⟨⟨a, a'⟩, b, b'⟩ ⟨⟨c, c'⟩, d, d'⟩
  simp only [gtensor, Matrix.reindex_apply, Matrix.submatrix_apply, regroupBip,
    Equiv.prodProdProdComm, Equiv.symm, Equiv.coe_fn_mk, Matrix.kroneckerMap_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

/-- **The relative entropy of entanglement is subadditive:** `E_R(ρ ⊗ τ) ≤ E_R(ρ) + E_R(τ)`, where
the two systems of each party are grouped. -/
theorem relEntEntanglement_groupedProd_le (ρ : MState (A × B)) (τ : MState (A' × B')) :
    relEntEntanglement (groupedProd ρ τ) ≤ relEntEntanglement ρ + relEntEntanglement τ := by
  rw [relEntEntanglement, relEntEntanglement, relEntEntanglement]
  simp only [ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf₂ fun υ hυ => le_iInf₂ fun σ hσ => ?_
  change relEntEntanglement (groupedProd ρ τ) ≤ _
  refine (relEntEntanglement_le_of_separable
    (isSeparable_groupedProd (ρ := σ) (τ := υ) hσ hυ)).trans (le_of_eq ?_)
  rw [groupedProd, groupedProd, qRelativeEnt_relabel, qRelativeEnt_additive]

/-- A separable state has relative entropy of entanglement zero. -/
theorem relEntEntanglement_eq_zero_of_isSeparable {ρ : MState (A × B)} (hρ : ρ.IsSeparable) :
    relEntEntanglement ρ = 0 :=
  le_antisymm ((relEntEntanglement_le_of_separable hρ).trans (qRelEntropy_self ρ).le) zero_le

end RelEnt

/-! ## One use of a channel -/

section Use

variable {A B X Y κ ι : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype κ] [Fintype ι]

/-- The output `∑ⱼ Eⱼ M Eⱼᴴ` of a channel from `X` to `Y` with Kraus operators `Eⱼ`. -/
noncomputable def channelOut (E : κ → Matrix Y X ℂ) (M : Matrix X X ℂ) : Matrix Y Y ℂ :=
  ∑ j, E j * M * (E j)ᴴ

variable (A B) in
/-- The operator `1 ⊗ M ⊗ 1` that takes the system `X` from the first party, applies
`M : X → Y` and hands `Y` to the second party. -/
def sendOp (M : Matrix Y X ℂ) : Matrix (A × (B × Y)) ((A × X) × B) ℂ :=
  Matrix.of fun p q => if p.1 = q.1.1 ∧ p.2.1 = q.2 then M p.2.2 q.1.2 else 0

/-- **One use of a channel** on a state shared by two parties: the first party holds `A` and `X`,
the second holds `B`. The system `X` is sent through the channel with Kraus operators `Eⱼ`, and the
second party receives the output `Y`. Entries are in `channelUse_apply`. -/
noncomputable def channelUse (E : κ → Matrix Y X ℂ) (ρ : Matrix ((A × X) × B) ((A × X) × B) ℂ) :
    Matrix (A × (B × Y)) (A × (B × Y)) ℂ :=
  ∑ j, sendOp A B (E j) * ρ * (sendOp A B (E j))ᴴ

/-- The block of `ρ` with fixed indices of `A` and `B`, a matrix on `X`. -/
def sendBlock (ρ : Matrix ((A × X) × B) ((A × X) × B) ℂ) (r s : A × B) : Matrix X X ℂ :=
  Matrix.of fun x x' => ρ ((r.1, x), r.2) ((s.1, x'), s.2)

omit [Fintype Y] [DecidableEq Y] [DecidableEq X] in
private theorem sendOp_conj_apply (M : Matrix Y X ℂ)
    (ρ : Matrix ((A × X) × B) ((A × X) × B) ℂ) (p q : A × (B × Y)) :
    (sendOp A B M * ρ * (sendOp A B M)ᴴ) p q =
      (M * sendBlock ρ (p.1, p.2.1) (q.1, q.2.1) * Mᴴ) p.2.2 q.2.2 := by
  have h : ∀ (N : Matrix ((A × X) × B) (A × (B × Y)) ℂ),
      (sendOp A B M * N) p q = ∑ x, M p.2.2 x * N ((p.1, x), p.2.1) q := by
    intro N
    simp only [Matrix.mul_apply, sendOp, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
      ite_and]
    rw [Finset.sum_eq_single p.1 (fun a _ ha => by simp [Ne.symm ha]) (by simp)]
    simp
  have h' : ∀ (r : (A × X) × B), (ρ * (sendOp A B M)ᴴ) r q =
      ∑ x, ρ r ((q.1, x), q.2.1) * star (M q.2.2 x) := by
    intro r
    simp only [Matrix.mul_apply, sendOp, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_prod_type, ite_and, apply_ite star, star_zero, mul_ite, mul_zero]
    rw [Finset.sum_eq_single q.1 (fun a _ ha => by simp [Ne.symm ha]) (by simp)]
    simp
  rw [Matrix.mul_assoc, h, Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [h', Matrix.mul_apply]
  rfl

omit [Fintype Y] [DecidableEq Y] [DecidableEq X] in
/-- The channel acts on every block of the state. -/
theorem channelUse_apply (E : κ → Matrix Y X ℂ) (ρ : Matrix ((A × X) × B) ((A × X) × B) ℂ)
    (p q : A × (B × Y)) :
    channelUse E ρ p q =
      channelOut E (sendBlock ρ (p.1, p.2.1) (q.1, q.2.1)) p.2.2 q.2.2 := by
  simp only [channelUse, channelOut, Matrix.sum_apply, sendOp_conj_apply]

omit [DecidableEq Y] in
/-- One use of a channel sends density operators to density operators. -/
theorem isDensityOperator_channelUse {E : κ → Matrix Y X ℂ} (hE : ∑ j, (E j)ᴴ * E j = 1)
    {ρ : Matrix ((A × X) × B) ((A × X) × B) ℂ} (hρ : IsDensityOperator ρ) :
    IsDensityOperator (channelUse E ρ) := by
  refine ⟨Matrix.posSemidef_sum _ fun j _ => hρ.1.mul_mul_conjTranspose_same _, ?_⟩
  have h1 : (channelUse E ρ).trace =
      ∑ a, ∑ b, (channelOut E (sendBlock ρ (a, b) (a, b))).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, channelUse_apply, Fintype.sum_prod_type]
  have h2 : ∀ M : Matrix X X ℂ, (channelOut E M).trace = M.trace := by
    intro M
    rw [channelOut, Matrix.trace_sum, sum_trace_conj_eq hE]
  rw [h1, ← hρ.2]
  simp only [h2]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, sendBlock, Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable {d : ℕ}

/-- The normalized **Choi state** of a channel with input `ℂᵈ`: one half of the maximally entangled
state is sent through the channel. The first factor is the half that is kept. -/
noncomputable def choiState (E : κ → Matrix Y (Fin d) ℂ) : Matrix (Fin d × Y) (Fin d × Y) ℂ :=
  Matrix.of fun p q => (d : ℂ)⁻¹ * channelOut E (Matrix.single p.1 q.1 1) p.2 q.2

private noncomputable def choiCol (E : κ → Matrix Y (Fin d) ℂ) (j : κ) : Fin d × Y → ℂ :=
  fun p => ((Real.sqrt d : ℝ) : ℂ)⁻¹ * E j p.2 p.1

private theorem sqrt_inv_sq (d : ℕ) :
    ((Real.sqrt d : ℝ) : ℂ)⁻¹ * ((Real.sqrt d : ℝ) : ℂ)⁻¹ = (d : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d)]
  simp

private theorem star_sqrt_inv (d : ℕ) :
    star (((Real.sqrt d : ℝ) : ℂ)⁻¹) = ((Real.sqrt d : ℝ) : ℂ)⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]

omit [Fintype Y] [DecidableEq Y] in
private theorem choiState_eq_sum (E : κ → Matrix Y (Fin d) ℂ) :
    choiState E = ∑ j, Matrix.vecMulVec (choiCol E j) (star (choiCol E j)) := by
  ext p q
  simp only [choiState, channelOut, Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, choiCol, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [star_mul', star_sqrt_inv, ← sqrt_inv_sq]
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, mul_ite, ite_mul,
    mul_one, mul_zero, zero_mul, ite_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

omit [DecidableEq Y] in
/-- The Choi state of a channel is a density operator. -/
theorem isDensityOperator_choiState [NeZero d] {E : κ → Matrix Y (Fin d) ℂ}
    (hE : ∑ j, (E j)ᴴ * E j = 1) : IsDensityOperator (choiState E) := by
  constructor
  · rw [choiState_eq_sum]
    exact Matrix.posSemidef_sum _ fun j _ => Matrix.posSemidef_vecMulVec_self_star _
  · have h : ∀ i, ∑ y, channelOut E (Matrix.single i i 1) y y = 1 := by
      intro i
      have h1 := sum_trace_conj_eq hE (Matrix.single i i 1)
      rw [← Matrix.trace_sum, Matrix.trace_single_eq_same] at h1
      exact h1
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, choiState, Matrix.of_apply,
      ← Finset.mul_sum, h]
    simp [Nat.cast_ne_zero.2 (NeZero.ne d)]

/-- A channel commutes with teleportation corrections: the unitaries `U k` form a teleportation
basis, and a unitary `U k` before the channel is equivalent to a unitary `C k` after it. -/
structure IsTeleportationCovariant [DecidableEq ι] (E : κ → Matrix Y (Fin d) ℂ)
    (U : ι → Matrix (Fin d) (Fin d) ℂ) (C : ι → Matrix Y Y ℂ) : Prop where
  /-- The operators `U k` are `d²` orthogonal unitaries. -/
  basis : IsCompleteUnitaryBasis U
  /-- The corrections after the channel are unitary. -/
  unitary : ∀ k, (C k)ᴴ * C k = 1
  /-- `Φ(U M Uᴴ) = C Φ(M) Cᴴ`. -/
  covariant : ∀ k M, channelOut E (U k * M * (U k)ᴴ) = C k * channelOut E M * (C k)ᴴ

variable (A) in
/-- The first party's operator: the identity on `A` and `⟨Φ_k|` on the system to be sent and the
first half of the Choi state. -/
noncomputable def teleAlice (U : ι → Matrix (Fin d) (Fin d) ℂ) (k : ι) :
    Matrix A ((A × Fin d) × Fin d) ℂ :=
  Matrix.of fun a q => if a = q.1.1 then star (bellKet U k (q.1.2, q.2) 0) else 0

omit [Fintype B] in
private theorem teleAlice_complete [NeZero d] [DecidableEq ι]
    {U : ι → Matrix (Fin d) (Fin d) ℂ} (hU : IsCompleteUnitaryBasis U) :
    ∑ k, (teleAlice A U k)ᴴ * teleAlice A U k = 1 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  ext ⟨⟨a, x⟩, i⟩ ⟨⟨a', x'⟩, i'⟩
  have h := hU.completeness x' i' x i
  rw [Matrix.sum_apply]
  have h1 : ∀ k, ((teleAlice A U k)ᴴ * teleAlice A U k) ((a, x), i) ((a', x'), i') =
      if a = a' then (d : ℂ)⁻¹ * (star (U k x' i') * U k x i) else 0 := by
    intro k
    rw [Matrix.mul_apply, Finset.sum_eq_single a (fun b _ hb => by simp [teleAlice, hb]) (by simp)]
    by_cases haa : a = a'
    · simp only [teleAlice, Matrix.conjTranspose_apply, Matrix.of_apply, haa, ite_true, star_star,
        bellKet_apply, star_mul', star_sqrt_inv, ← sqrt_inv_sq]
      ring
    · simp [teleAlice, haa]
  simp only [h1]
  by_cases haa : a = a'
  · simp only [haa, ite_true, ← Finset.mul_sum, h, Matrix.one_apply, Prod.mk.injEq, true_and]
    by_cases h2 : x' = x ∧ i' = i
    · simp [h2.1, h2.2, hd]
    · have h3 : ¬ (x = x' ∧ i = i') := fun h3 => h2 ⟨h3.1.symm, h3.2.symm⟩
      simp [h2, h3]
  · simp [haa]

variable (A B) in
/-- The state `ρ ⊗ J` is prepared from `ρ` by appending the columns of `J`. -/
private noncomputable def appendOp (v : Fin d × Y → ℂ) :
    Matrix (((A × Fin d) × Fin d) × (B × Y)) ((A × Fin d) × B) ℂ :=
  Matrix.of fun p q => if p.1.1 = q.1 ∧ p.2.1 = q.2 then v (p.1.2, p.2.2) else 0

omit [Fintype Y] [DecidableEq Y] in
private theorem gtensor_vecMulVec (ρ : Matrix ((A × Fin d) × B) ((A × Fin d) × B) ℂ)
    (v : Fin d × Y → ℂ) :
    gtensor ρ (Matrix.vecMulVec v (star v)) = appendOp A B v * ρ * (appendOp A B v)ᴴ := by
  have h : ∀ (N : Matrix ((A × Fin d) × B) (((A × Fin d) × Fin d) × (B × Y)) ℂ) (p q),
      (appendOp A B v * N) p q = v (p.1.2, p.2.2) * N (p.1.1, p.2.1) q := by
    intro N p q
    rw [Matrix.mul_apply, Finset.sum_eq_single (p.1.1, p.2.1)]
    · simp [appendOp]
    · intro r _ hr
      have h1 : ¬ (p.1.1 = r.1 ∧ p.2.1 = r.2) := fun h1 => hr (Prod.ext h1.1.symm h1.2.symm)
      rw [appendOp, Matrix.of_apply, ite_eq_right h1, zero_mul]
    · simp
  have h' : ∀ (r) (q : ((A × Fin d) × Fin d) × (B × Y)), (ρ * (appendOp A B v)ᴴ) r q =
      ρ r (q.1.1, q.2.1) * star (v (q.1.2, q.2.2)) := by
    intro r q
    rw [Matrix.mul_apply, Finset.sum_eq_single (q.1.1, q.2.1)]
    · simp [appendOp]
    · intro s _ hs
      have h1 : ¬ (q.1.1 = s.1 ∧ q.2.1 = s.2) := fun h1 => hs (Prod.ext h1.1.symm h1.2.symm)
      rw [appendOp, Matrix.conjTranspose_apply, Matrix.of_apply, ite_eq_right h1, star_zero,
        mul_zero]
    · simp
  ext p q
  rw [Matrix.mul_assoc, h, h']
  obtain ⟨⟨a, a'⟩, b, b'⟩ := p
  obtain ⟨⟨c, c'⟩, e, e'⟩ := q
  simp only [gtensor, Matrix.reindex_apply, Matrix.submatrix_apply, regroupBip,
    Equiv.prodProdProdComm, Equiv.symm, Equiv.coe_fn_mk, Matrix.kroneckerMap_apply,
    Matrix.vecMulVec_apply, Pi.star_apply]
  ring

omit [DecidableEq Y] [Fintype κ] [Fintype ι] in
/-- Contracting with `⟨Φ_k|` and correcting turns an appended Choi column into the operator
`d⁻¹ C_k E_j U_kᴴ` on the system to be sent. -/
private theorem tele_mul_append (E : κ → Matrix Y (Fin d) ℂ) (U : ι → Matrix (Fin d) (Fin d) ℂ)
    (C : ι → Matrix Y Y ℂ) (k : ι) (j : κ) :
    (teleAlice A U k ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ C k)) * appendOp A B (choiCol E j) =
      sendOp A B ((d : ℂ)⁻¹ • (C k * E j * (U k)ᴴ)) := by
  ext ⟨a, b, y⟩ ⟨⟨a', x⟩, b'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a' (fun c _ hc => by simp [appendOp, hc]) (by simp),
    Finset.sum_eq_single x (fun c _ hc => by simp [appendOp, hc]) (by simp)]
  have h1 : ∀ i : Fin d, (∑ c : B, ∑ y', (teleAlice A U k ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ C k))
      (a, b, y) (((a', x), i), c, y') *
        appendOp A B (choiCol E j) (((a', x), i), c, y') ((a', x), b')) =
      if a = a' ∧ b = b' then
        (d : ℂ)⁻¹ * ∑ y', star (U k x i) * (C k y y' * E j y' i) else 0 := by
    intro i
    rw [Finset.sum_eq_single b' (fun c _ hc => by simp [appendOp, hc]) (by simp)]
    by_cases hab : a = a' ∧ b = b'
    · rw [ite_eq_left hab, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ => ?_
      simp only [Matrix.kroneckerMap_apply, teleAlice, Matrix.of_apply, hab.1, hab.2, ite_true,
        Matrix.one_apply_eq, appendOp, and_self, choiCol, bellKet_apply, star_mul', star_sqrt_inv,
        ← sqrt_inv_sq]
      ring
    · rw [ite_eq_right hab]
      refine Finset.sum_eq_zero fun y' _ => ?_
      rcases not_and_or.1 hab with h | h
      · simp [Matrix.kroneckerMap_apply, teleAlice, h]
      · simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne h]
  simp only [h1]
  by_cases hab : a = a' ∧ b = b'
  · simp only [hab, and_self, ite_true, sendOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.conjTranspose_apply, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
  · simp only [ite_eq_right hab, Finset.sum_const_zero, sendOp, Matrix.of_apply]

/-- **A channel use is a product Kraus map on the Choi state (teleportation).** For a channel that
commutes with teleportation corrections, the first party measures the system to be sent together
with its half of the Choi state in the basis `Φ_k`, and the second applies `C k`. The sum over the
`d²` outcomes is exactly one use of the channel, for every matrix `ρ`. -/
theorem IsTeleportationCovariant.prodKrausMap_gtensor_choiState [NeZero d] [DecidableEq ι]
    {E : κ → Matrix Y (Fin d) ℂ} {U : ι → Matrix (Fin d) (Fin d) ℂ} {C : ι → Matrix Y Y ℂ}
    (h : IsTeleportationCovariant E U C)
    (ρ : Matrix ((A × Fin d) × B) ((A × Fin d) × B) ℂ) :
    prodKrausMap (teleAlice A U) (fun k => (1 : Matrix B B ℂ) ⊗ₖ C k) (gtensor ρ (choiState E)) =
      channelUse E ρ := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have hg : gtensor ρ (choiState E) =
      ∑ j, appendOp A B (choiCol E j) * ρ * (appendOp A B (choiCol E j))ᴴ := by
    simp only [← gtensor_vecMulVec, choiState_eq_sum]
    ext p q
    simp only [gtensor, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.sum_apply, Finset.mul_sum]
  have h1 : ∀ k, (teleAlice A U k ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ C k)) *
      gtensor ρ (choiState E) * (teleAlice A U k ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ C k))ᴴ =
      ((d : ℂ)⁻¹ * (d : ℂ)⁻¹) • channelUse E ρ := by
    intro k
    have hUU := h.basis.unitary k
    have hUU' : U k * (U k)ᴴ = 1 := mul_eq_one_comm.1 hUU
    rw [hg, Matrix.mul_sum, Matrix.sum_mul]
    have h2 : ∀ j, (teleAlice A U k ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ C k)) *
        (appendOp A B (choiCol E j) * ρ * (appendOp A B (choiCol E j))ᴴ) *
        (teleAlice A U k ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ C k))ᴴ =
        sendOp A B ((d : ℂ)⁻¹ • (C k * E j * (U k)ᴴ)) * ρ *
          (sendOp A B ((d : ℂ)⁻¹ • (C k * E j * (U k)ᴴ)))ᴴ := by
      intro j
      rw [← tele_mul_append, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    simp only [h2]
    ext p q
    rw [Matrix.sum_apply, Matrix.smul_apply, channelUse_apply]
    simp only [sendOp_conj_apply]
    set R := sendBlock ρ (p.1, p.2.1) (q.1, q.2.1)
    have h3 : ∀ j, (d : ℂ)⁻¹ • (C k * E j * (U k)ᴴ) * R * ((d : ℂ)⁻¹ • (C k * E j * (U k)ᴴ))ᴴ =
        ((d : ℂ)⁻¹ * (d : ℂ)⁻¹) • (C k * (E j * ((U k)ᴴ * R * U k) * (E j)ᴴ) * (C k)ᴴ) := by
      intro j
      have hs : star ((d : ℂ)⁻¹) = (d : ℂ)⁻¹ := by
        rw [star_inv₀, Complex.star_def, Complex.conj_natCast]
      rw [Matrix.conjTranspose_smul, hs, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have h4 : channelOut E R = C k * channelOut E ((U k)ᴴ * R * U k) * (C k)ᴴ := by
      rw [← h.covariant]
      congr 1
      calc R = (U k * (U k)ᴴ) * R * (U k * (U k)ᴴ) := by
            rw [hUU', Matrix.one_mul, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [h4, channelOut, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h3, Matrix.smul_apply, smul_eq_mul]
  rw [prodKrausMap]
  simp only [h1, Finset.sum_const, Finset.card_univ, h.basis.card_eq]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have h5 : ((d * d : ℕ) : ℂ) * ((d : ℂ)⁻¹ * (d : ℂ)⁻¹) = 1 := by
    push_cast
    field_simp
  rw [h5, one_smul]

/-- The operators of the teleportation step are trace preserving. -/
theorem IsTeleportationCovariant.isProductKrausMap [NeZero d] [DecidableEq ι]
    {E : κ → Matrix Y (Fin d) ℂ} {U : ι → Matrix (Fin d) (Fin d) ℂ} {C : ι → Matrix Y Y ℂ}
    (h : IsTeleportationCovariant E U C) :
    IsProductKrausMap (prodKrausMap (teleAlice A U)
      (fun k => (1 : Matrix B B ℂ) ⊗ₖ C k)) := by
  refine isProductKrausMap_of_fintype ?_
  have h1 : ∀ k, (teleAlice A U k ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ C k))ᴴ *
      (teleAlice A U k ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ C k)) =
      ((teleAlice A U k)ᴴ * teleAlice A U k) ⊗ₖ (1 : Matrix (B × Y) (B × Y) ℂ) := by
    intro k
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.one_mul, h.unitary k,
      Matrix.one_kronecker_one]
  simp only [h1]
  refine Eq.trans ?_ Matrix.one_kronecker_one
  rw [← teleAlice_complete (A := A) h.basis]
  ext p q
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]

/-- **One use raises the relative entropy of entanglement by at most that of the Choi state:**
`E_R(after) ≤ E_R(before) + E_R(J)`, for every state and any systems already held by the two
parties. Stated for channels that commute with teleportation corrections. -/
theorem relEntEntanglement_channelUse_le [NeZero d] [DecidableEq ι]
    {E : κ → Matrix Y (Fin d) ℂ} {U : ι → Matrix (Fin d) (Fin d) ℂ} {C : ι → Matrix Y Y ℂ}
    (h : IsTeleportationCovariant E U C) {J : MState (Fin d × Y)} (hJ : J.m = choiState E)
    {ρ : MState ((A × Fin d) × B)} {ω : MState (A × (B × Y))} (hω : ω.m = channelUse E ρ.m) :
    relEntEntanglement ω ≤ relEntEntanglement ρ + relEntEntanglement J := by
  refine (h.isProductKrausMap.relEntEntanglement_le (ρ := groupedProd ρ J) ?_).trans
    (relEntEntanglement_groupedProd_le ρ J)
  rw [groupedProd_m, hJ, h.prodKrausMap_gtensor_choiState, hω]

end Use

/-! ## Pauli channels -/

section Pauli

private theorem pauliOp_comm_sign (i k : Fin 4) : ∃ ε : ℂ, ε * star ε = 1 ∧
    pauliOp i * pauliOp k = ε • (pauliOp k * pauliOp i) := by
  refine ⟨if i = 0 ∨ k = 0 ∨ i = k then 1 else -1, by split_ifs <;> simp, ?_⟩
  fin_cases i <;> fin_cases k <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [pauliOp, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Pauli channels commute with teleportation corrections:** the correction after the channel is
the same Pauli matrix, and the sign from exchanging two Pauli matrices cancels. -/
theorem isTeleportationCovariant_pauliKraus (p : Fin 4 → ℝ) :
    IsTeleportationCovariant (pauliKraus p) pauliOp pauliOp where
  basis := pauliUEB_isCompleteUnitaryBasis
  unitary k := by rw [pauliOp_conjTranspose, pauliOp_mul_self]
  covariant k M := by
    simp only [channelOut, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨ε, hε, h⟩ := pauliOp_comm_sign i k
    have h1 : pauliKraus p i * pauliOp k = ε • (pauliOp k * pauliKraus p i) := by
      simp only [pauliKraus, Matrix.smul_mul, Matrix.mul_smul, h]
      exact smul_comm _ _ _
    calc pauliKraus p i * (pauliOp k * M * (pauliOp k)ᴴ) * (pauliKraus p i)ᴴ
        = (pauliKraus p i * pauliOp k) * M * (pauliKraus p i * pauliOp k)ᴴ := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = (ε * star ε) • ((pauliOp k * pauliKraus p i) * M * (pauliOp k * pauliKraus p i)ᴴ) := by
          rw [h1, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul]
      _ = _ := by
          rw [hε, one_smul, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]

/-- The Choi state of a Pauli channel is the Bell-diagonal state with the same weights. -/
theorem choiState_pauliKraus {p : Fin 4 → ℝ} (h0 : ∀ i, 0 ≤ p i) :
    choiState (pauliKraus p) = bellDiagState p := by
  rw [← pauliChannelChoiState_eq_bellDiagState h0]
  ext a b
  simp [choiState, pauliChannelChoiState, choiMatrix, channelOut, krausMap]

/-- The label of the product of two Pauli matrices. -/
private def pauliThird (i j : Fin 4) : Fin 4 :=
  (!![0, 1, 2, 3; 1, 0, 3, 2; 2, 3, 0, 1; 3, 2, 1, 0] : Matrix (Fin 4) (Fin 4) (Fin 4)) i j

/-- The spectral projections `(1 ± σ)/2` of a Pauli matrix. -/
private noncomputable def pauliProj (c : Fin 4) (b : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2⁻¹ : ℂ) • (1 + (if b then (1 : ℂ) else -1) • pauliOp c)

private theorem pauliProj_posSemidef (c : Fin 4) (b : Bool) : (pauliProj c b).PosSemidef := by
  have h1 : (pauliProj c b)ᴴ * pauliProj c b = pauliProj c b := by
    have h2 := pauliOp_mul_self c
    have h3 : (pauliProj c b)ᴴ = pauliProj c b := by
      cases b <;> simp [pauliProj, Matrix.conjTranspose_smul, pauliOp_conjTranspose]
    rw [h3]
    cases b <;>
    · simp only [pauliProj, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul,
        Matrix.one_mul, Matrix.mul_one, h2, ite_true, Bool.false_eq_true, ite_false, one_smul,
        neg_smul, Matrix.neg_mul, Matrix.mul_neg]
      module
  rw [← h1]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private theorem pauliProj_conj (c : Fin 4) (b : Bool) (x y : Fin 2) :
    star (pauliProj c b x y) = pauliProj c b y x :=
  (pauliProj_posSemidef c b).isHermitian.apply y x

/-- The projections of `X`, `Y` and `Z` have rank one. -/
private theorem pauliProj_rank_one {c : Fin 4} (hc : c ≠ 0) (b : Bool) (x a z y : Fin 2) :
    pauliProj c b x a * pauliProj c b z y = pauliProj c b x y * pauliProj c b z a := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  fin_cases c
  · exact absurd rfl hc
  all_goals
    cases b <;> fin_cases x <;> fin_cases a <;> fin_cases z <;> fin_cases y <;>
      simp [pauliProj, pauliOp, pauliX, pauliY, pauliZ] <;>
      first
      | ring1
      | linear_combination (1 / 4) * hI
      | linear_combination (-1 / 4) * hI

private theorem pauliThird_ne_zero : ∀ i j : Fin 4, i ≠ j → pauliThird i j ≠ 0 := by
  decide

private theorem pauliOp_mul_third (i j : Fin 4) : ∃ ω : ℂ, ω * star ω = 1 ∧
    pauliOp i * pauliOp (pauliThird i j) = ω • pauliOp j := by
  refine ⟨(!![1, 1, 1, 1; 1, 1, -Complex.I, Complex.I; 1, Complex.I, 1, -Complex.I;
    1, -Complex.I, Complex.I, 1] : Matrix (Fin 4) (Fin 4) ℂ) i j, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp
  · fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [pauliThird, pauliOp, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The equal mixture of two Bell states is a mixture of two product states.** -/
private theorem bellBlock_add_eq {i j : Fin 4} (hij : i ≠ j) :
    bellBlock i + bellBlock j = ∑ b : Bool, ((2 : ℂ) • (pauliProj (pauliThird i j) b)ᵀ) ⊗ₖ
      (pauliOp i * pauliProj (pauliThird i j) b * (pauliOp i)ᴴ) := by
  obtain ⟨ω, hω, h⟩ := pauliOp_mul_third i j
  set c := pauliThird i j with hc
  have hc0 : c ≠ 0 := pauliThird_ne_zero i j hij
  let R : Bool → Matrix (Fin 2) (Fin 2) ℂ := fun b => pauliOp i * pauliProj c b
  have h1 : pauliOp i = R true + R false := by
    simp only [R, ← Matrix.mul_add, pauliProj]
    nth_rewrite 1 [← Matrix.mul_one (pauliOp i)]
    congr 1
    simp only [ite_true, Bool.false_eq_true, ite_false]
    module
  have h2 : ω • pauliOp j = R true - R false := by
    rw [← h]
    simp only [R, ← Matrix.mul_sub, pauliProj]
    congr 1
    simp only [ite_true, Bool.false_eq_true, ite_false]
    module
  have h3 : ∀ (b : Bool) (x a y d : Fin 2), R b x a * star (R b y d) =
      pauliProj c b d a * (pauliOp i * pauliProj c b * (pauliOp i)ᴴ) x y := by
    intro b x a y d
    have hR : ∀ x a, R b x a = ∑ u, pauliOp i x u * pauliProj c b u a :=
      fun x a => Matrix.mul_apply
    rw [hR, hR, star_sum, Finset.sum_mul_sum, conj_apply_eq_sum, Fintype.sum_prod_type,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [star_mul', pauliProj_conj]
    linear_combination (pauliOp i x u * star (pauliOp i y v)) * pauliProj_rank_one hc0 b u a d v
  ext ⟨a, x⟩ ⟨d, y⟩
  have h4 : pauliOp j x a * star (pauliOp j y d) =
      (R true x a - R false x a) * star (R true y d - R false y d) := by
    rw [← Matrix.sub_apply, ← Matrix.sub_apply, ← h2, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul, star_mul']
    linear_combination (-(pauliOp j x a * star (pauliOp j y d))) * hω
  have h5 : pauliOp i x a * star (pauliOp i y d) =
      (R true x a + R false x a) * star (R true y d + R false y d) := by
    rw [← Matrix.add_apply, ← Matrix.add_apply, ← h1]
  simp only [Matrix.add_apply, bellBlock_apply, Fintype.sum_bool, Matrix.kroneckerMap_apply,
    Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
  rw [h4, h5, star_add, star_sub]
  linear_combination 2 * h3 true x a y d + 2 * h3 false x a y d

/-- The weights of the separable state: `½` for the label `m`, and the other weights rescaled to the
sum `½`. If all weight is on `m`, the other half is distributed evenly. -/
private noncomputable def sepWeights (p : Fin 4 → ℝ) (m i : Fin 4) : ℝ :=
  if i = m then 1 / 2 else if p m = 1 then 1 / 6 else p i / (2 * (1 - p m))

private theorem sum_erase_eq {p : Fin 4 → ℝ} (hsum : ∑ i, p i = 1) (m : Fin 4) :
    ∑ i ∈ Finset.univ.erase m, p i = 1 - p m := by
  rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ m), add_sub_cancel_left]

private theorem sepWeights_nonneg {p : Fin 4 → ℝ} (h0 : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (m i : Fin 4) : 0 ≤ sepWeights p m i := by
  have h1 : p m ≤ 1 := by
    rw [← hsum]; exact Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ m)
  unfold sepWeights
  split_ifs
  · norm_num
  · norm_num
  · exact div_nonneg (h0 i) (by linarith)

private theorem sum_erase_sepWeights {p : Fin 4 → ℝ} (hsum : ∑ i, p i = 1) (m : Fin 4) :
    ∑ i ∈ Finset.univ.erase m, sepWeights p m i = 1 / 2 := by
  have h1 : ∀ i ∈ Finset.univ.erase m, sepWeights p m i =
      if p m = 1 then 1 / 6 else p i / (2 * (1 - p m)) := fun i hi => by
    rw [sepWeights, ite_eq_right (Finset.ne_of_mem_erase hi)]
  rw [Finset.sum_congr rfl h1]
  by_cases h : p m = 1
  · simp [h, Finset.card_erase_of_mem]
    norm_num
  · have h2 : 1 - p m ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    simp only [h, ite_false]
    rw [← Finset.sum_div, sum_erase_eq hsum]
    field_simp

private theorem sum_sepWeights {p : Fin 4 → ℝ} (hsum : ∑ i, p i = 1) (m : Fin 4) :
    ∑ i, sepWeights p m i = 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), sum_erase_sepWeights hsum, sepWeights]
  norm_num

/-- The Bell-diagonal state with weights summing to one is a density operator. -/
theorem isDensityOperator_bellDiagState {p : Fin 4 → ℝ} (h0 : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) : IsDensityOperator (bellDiagState p) := by
  refine ⟨Matrix.posSemidef_sum _ fun i _ => (bellBlock_posSemidef i).smul
    (Complex.zero_le_real.2 (div_nonneg (h0 i) zero_le_two)), ?_⟩
  rw [bellDiagState, Matrix.trace_sum]
  simp only [Matrix.trace_smul, bellBlock_trace, smul_eq_mul]
  have h1 : ∀ i, ((p i / 2 : ℝ) : ℂ) * 2 = (p i : ℂ) := fun i => by push_cast; ring
  simp only [h1]
  exact_mod_cast hsum

private theorem isSeparable_sepWeights {p : Fin 4 → ℝ} (h0 : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (m : Fin 4) {σ : MState (Fin 2 × Fin 2)}
    (hσ : σ.m = bellDiagState (sepWeights p m)) : σ.IsSeparable := by
  let w : Fin 4 → ℝ := fun j => if j = m then 0 else sepWeights p m j / 2
  have hw : ∀ j, 0 ≤ w j := fun j => by
    simp only [w]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (sepWeights_nonneg h0 hsum m j) zero_le_two
  refine isSeparable_of_sum_kronecker (ι := Fin 4 × Bool)
    (P := fun q => ((w q.1 : ℝ) : ℂ) • ((2 : ℂ) • (pauliProj (pauliThird m q.1) q.2)ᵀ))
    (Q := fun q => pauliOp m * pauliProj (pauliThird m q.1) q.2 * (pauliOp m)ᴴ)
    (fun q => ((pauliProj_posSemidef _ _).transpose.smul zero_le_two).smul
      (Complex.zero_le_real.2 (hw _)))
    (fun q => (pauliProj_posSemidef _ _).mul_mul_conjTranspose_same _) ?_
  rw [hσ, Fintype.sum_prod_type]
  have h1 : ∀ j, (∑ b : Bool, (((w j : ℝ) : ℂ) • ((2 : ℂ) • (pauliProj (pauliThird m j) b)ᵀ)) ⊗ₖ
      (pauliOp m * pauliProj (pauliThird m j) b * (pauliOp m)ᴴ)) =
      ((w j : ℝ) : ℂ) • (bellBlock m + bellBlock j) := by
    intro j
    by_cases hj : j = m
    · simp [w, hj]
    · rw [bellBlock_add_eq (Ne.symm hj), Finset.smul_sum]
      exact Finset.sum_congr rfl fun b _ => Matrix.smul_kronecker _ _ _
  simp only [h1]
  have h2 : ∑ j, w j = 1 / 4 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
    have h3 : ∑ j ∈ Finset.univ.erase m, w j = ∑ j ∈ Finset.univ.erase m, sepWeights p m j / 2 :=
      Finset.sum_congr rfl fun j hj => by simp [w, Finset.ne_of_mem_erase hj]
    rw [h3, ← Finset.sum_div, sum_erase_sepWeights hsum]
    norm_num [w]
  have h4 : ∀ j, ((sepWeights p m j / 2 : ℝ) : ℂ) • bellBlock j =
      ((w j : ℝ) : ℂ) • bellBlock j + (if j = m then ((1 / 4 : ℝ) : ℂ) • bellBlock m else 0) := by
    intro j
    by_cases hj : j = m
    · subst hj
      norm_num [w, sepWeights]
    · simp [w, hj]
  rw [bellDiagState, Finset.sum_congr rfl fun j _ => h4 j, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ m, ite_eq_left (Finset.mem_univ m)]
  simp only [smul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, h2, add_comm]

/-- **The relative entropy of entanglement of the Choi state of a Pauli channel** is at most
`ln 2 - h(pₘ)` nats for each of the four weights `pₘ`, where `h` is the binary entropy. The
separable state has the weight `½` in place of `pₘ` and the other weights rescaled to the sum `½`.
The bound is of interest for a weight `pₘ ≥ ½`; the proof does not need this. -/
theorem relEntEntanglement_choiState_pauliKraus_le {p : Fin 4 → ℝ} (h0 : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (m : Fin 4) {J : MState (Fin 2 × Fin 2)}
    (hJ : J.m = choiState (pauliKraus p)) :
    relEntEntanglement J ≤ ENNReal.ofReal (Real.log 2 - Real.binEntropy (p m)) := by
  rw [choiState_pauliKraus h0] at hJ
  have hs0 := sepWeights_nonneg h0 hsum m
  have hs1 := sum_sepWeights hsum m
  have hd := isDensityOperator_bellDiagState hs0 hs1
  have hbell : ∀ q : Fin 4 → ℝ, bellDiagState q = ∑ i, (q i : ℂ) • Matrix.vecMulVec
      (fun x => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * aPauli i x 0)
      (star fun x => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * aPauli i x 0) := by
    intro q
    rw [bellDiagState]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := sqrt_inv_sq 2
    have h3 := star_sqrt_inv 2
    push_cast at h2 h3
    ext x y
    rw [Matrix.smul_apply, Matrix.smul_apply, bellBlock_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, star_mul', h3]
    simp only [aPauli, Matrix.of_apply, smul_eq_mul]
    push_cast
    linear_combination (-(q i : ℂ) * pauliOp i x.2 x.1 * star (pauliOp i y.2 y.1)) * h2
  have hunit : ∀ i : Fin 4, ∑ x, star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * aPauli i x 0) *
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * aPauli i x 0) = 1 := by
    intro i
    have h2 := sqrt_inv_sq 2
    have h3 := star_sqrt_inv 2
    push_cast at h2 h3
    have h4 := congrFun (congrFun (pauli_inner i i) 0) 0
    rw [Matrix.mul_apply] at h4
    simp only [Matrix.conjTranspose_apply, ite_true, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at h4
    calc _ = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
          ∑ x, star (aPauli i x 0) * aPauli i x 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [star_mul', h3]
          ring
      _ = 1 := by rw [h4, h2]; norm_num
  have h1 : p m ≤ 1 := by
    rw [← hsum]; exact Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ m)
  have hzero : p m = 1 → ∀ i, i ≠ m → p i = 0 := by
    intro h i hi
    have h2 := sum_erase_eq hsum m
    rw [h, sub_self, Finset.sum_eq_zero_iff_of_nonneg fun i _ => h0 i] at h2
    exact h2 i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
  have hac : ∀ i, sepWeights p m i = 0 → p i = 0 := by
    intro i h
    unfold sepWeights at h
    split_ifs at h with h2 h3
    · norm_num at h
    · norm_num at h
    · rcases div_eq_zero_iff.1 h with h4 | h4
      · exact h4
      · exact absurd (by linarith : p m = 1) h3
  refine (relEntEntanglement_le_of_separable
    (isSeparable_sepWeights h0 hsum m (toMState_m _ hd))).trans ?_
  refine (qRelativeEnt_mixture_le hunit h0 hsum hs0 hs1 hac (hJ.trans (hbell p))
    ((toMState_m _ hd).trans (hbell _))).trans (le_of_eq ?_)
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
  have h5 : ∀ i ∈ Finset.univ.erase m,
      p i * (Real.log (p i) - Real.log (sepWeights p m i)) =
        p i * (Real.log 2 + Real.log (1 - p m)) := by
    intro i hi
    have hi' := Finset.ne_of_mem_erase hi
    by_cases hp : p i = 0
    · simp [hp]
    have h6 : p m ≠ 1 := fun h => hp (hzero h i hi')
    have h7 : 1 - p m ≠ 0 := sub_ne_zero.2 (Ne.symm h6)
    rw [sepWeights, ite_eq_right hi', ite_eq_right h6, Real.log_div hp (by positivity),
      Real.log_mul two_ne_zero h7]
    ring
  rw [Finset.sum_congr rfl h5, ← Finset.sum_mul, sum_erase_eq hsum, sepWeights, ite_eq_left rfl,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog, one_div,
    Real.log_inv]
  ring

/-- A mixture of sums of two different Bell states is separable. -/
private theorem isSeparable_of_bellPairs {w : Fin 4 → ℝ} (hw : ∀ k, 0 ≤ w k)
    {s t : Fin 4 → Fin 4} (hst : ∀ k, s k ≠ t k) {σ : MState (Fin 2 × Fin 2)}
    (hσ : σ.m = ∑ k, ((w k : ℝ) : ℂ) • (bellBlock (s k) + bellBlock (t k))) :
    σ.IsSeparable := by
  refine isSeparable_of_sum_kronecker (ι := Fin 4 × Bool)
    (P := fun q => ((w q.1 : ℝ) : ℂ) •
      ((2 : ℂ) • (pauliProj (pauliThird (s q.1) (t q.1)) q.2)ᵀ))
    (Q := fun q => pauliOp (s q.1) * pauliProj (pauliThird (s q.1) (t q.1)) q.2 *
      (pauliOp (s q.1))ᴴ)
    (fun q => ((pauliProj_posSemidef _ _).transpose.smul zero_le_two).smul
      (Complex.zero_le_real.2 (hw _)))
    (fun q => (pauliProj_posSemidef _ _).mul_mul_conjTranspose_same _) ?_
  rw [hσ, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [bellBlock_add_eq (hst k), Finset.smul_sum]
  exact Finset.sum_congr rfl fun b _ => (Matrix.smul_kronecker _ _ _).symm

/-- **A Bell-diagonal state in which no weight exceeds `1/2` is separable.** Sort the weights as
`q₀ ≤ q₁ ≤ q₂ ≤ q₃`. The state is a mixture of equal mixtures of two Bell states: the smallest
weight is paired with the largest, and the three remaining weights satisfy the triangle inequality. -/
theorem isSeparable_bellDiagState {p : Fin 4 → ℝ} (h0 : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hmax : ∀ i, p i ≤ 1 / 2) {σ : MState (Fin 2 × Fin 2)} (hσ : σ.m = bellDiagState p) :
    σ.IsSeparable := by
  let e := Tuple.sort p
  have hm : Monotone (p ∘ e) := Tuple.monotone_sort p
  have h01 : p (e 0) ≤ p (e 1) := hm (by decide)
  have h12 : p (e 1) ≤ p (e 2) := hm (by decide)
  have h23 : p (e 2) ≤ p (e 3) := hm (by decide)
  have hs : p (e 0) + p (e 1) + p (e 2) + p (e 3) = 1 := by
    rw [← hsum, ← Equiv.sum_comp e, Fin.sum_univ_four]
  have hne : ∀ i j, i ≠ j → e i ≠ e j := fun i j h => e.injective.ne h
  have h3 := hmax (e 3)
  have hp0 := h0 (e 0)
  refine isSeparable_of_bellPairs
    (w := ![p (e 0) / 2, (p (e 3) - p (e 0) + p (e 2) - p (e 1)) / 4,
      (p (e 3) - p (e 0) + p (e 1) - p (e 2)) / 4, (p (e 2) + p (e 1) + p (e 0) - p (e 3)) / 4])
    (s := ![e 3, e 3, e 3, e 2]) (t := ![e 0, e 2, e 1, e 1]) ?_ ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change 0 ≤ p (e 0) / 2
      linarith
    · change 0 ≤ (p (e 3) - p (e 0) + p (e 2) - p (e 1)) / 4
      linarith
    · change 0 ≤ (p (e 3) - p (e 0) + p (e 1) - p (e 2)) / 4
      linarith
    · change 0 ≤ (p (e 2) + p (e 1) + p (e 0) - p (e 3)) / 4
      linarith
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
    exact ⟨hne 3 0 (by decide), hne 3 2 (by decide), hne 3 1 (by decide), hne 2 1 (by decide)⟩
  · rw [hσ, bellDiagState, ← Equiv.sum_comp e, Fin.sum_univ_four, Fin.sum_univ_four]
    change _ = ((p (e 0) / 2 : ℝ) : ℂ) • (bellBlock (e 3) + bellBlock (e 0)) +
      (((p (e 3) - p (e 0) + p (e 2) - p (e 1)) / 4 : ℝ) : ℂ) •
        (bellBlock (e 3) + bellBlock (e 2)) +
      (((p (e 3) - p (e 0) + p (e 1) - p (e 2)) / 4 : ℝ) : ℂ) •
        (bellBlock (e 3) + bellBlock (e 1)) +
      (((p (e 2) + p (e 1) + p (e 0) - p (e 3)) / 4 : ℝ) : ℂ) •
        (bellBlock (e 2) + bellBlock (e 1))
    push_cast
    module

/-- The Choi state of a Pauli channel in which no weight exceeds `1/2` has relative entropy of
entanglement zero. -/
theorem relEntEntanglement_choiState_pauliKraus_eq_zero {p : Fin 4 → ℝ} (h0 : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (hmax : ∀ i, p i ≤ 1 / 2) {J : MState (Fin 2 × Fin 2)}
    (hJ : J.m = choiState (pauliKraus p)) : relEntEntanglement J = 0 :=
  relEntEntanglement_eq_zero_of_isSeparable
    (isSeparable_bellDiagState h0 hsum hmax (hJ.trans (choiState_pauliKraus h0)))

end Pauli

/-! ## The erasure channel -/

section Erasure

variable {d : ℕ}

/-- Kraus operators of the erasure channel on `ℂᵈ`: with probability `1 - p` the input arrives, and
with probability `p` the output is the flag state `Sum.inr ()`. -/
noncomputable def erasureKraus (d : ℕ) (p : ℝ) :
    Option (Fin d) → Matrix (Fin d ⊕ Unit) (Fin d) ℂ
  | none => Matrix.of fun y x => Sum.elim
      (fun i => if i = x then ((Real.sqrt (1 - p) : ℝ) : ℂ) else 0) (fun _ => 0) y
  | some j => Matrix.of fun y x => Sum.elim
      (fun _ => 0) (fun _ => if x = j then ((Real.sqrt p : ℝ) : ℂ) else 0) y

private theorem sqrt_mul_star {a : ℝ} (ha : 0 ≤ a) :
    ((Real.sqrt a : ℝ) : ℂ) * star ((Real.sqrt a : ℝ) : ℂ) = (a : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt ha]

/-- The output of the erasure channel: `(1 - p) M` on the system and `p tr M` on the flag. -/
theorem channelOut_erasureKraus {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (M : Matrix (Fin d) (Fin d) ℂ) :
    channelOut (erasureKraus d p) M =
      Matrix.fromBlocks (((1 - p : ℝ) : ℂ) • M) 0 0 (((p : ℂ) * M.trace) • 1) := by
  have ha := sqrt_mul_star (sub_nonneg.2 h1)
  have hb := sqrt_mul_star h0
  rw [channelOut, Fintype.sum_option]
  ext (i | i) (j | j)
  · simp only [Matrix.add_apply, Matrix.sum_apply, conj_apply_eq_sum, erasureKraus, Matrix.of_apply,
      Sum.elim_inl, zero_mul, Finset.sum_const_zero, add_zero, Matrix.fromBlocks_apply₁₁,
      Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (i, j)]
    · simp only [ite_true]
      linear_combination M i j * ha
    · rintro ⟨a, b⟩ - hab
      by_cases hi : i = a
      · have hj : j ≠ b := fun hj => hab (by rw [hi, hj])
        simp [hj]
      · simp [hi]
    · simp
  · simp [Matrix.sum_apply, conj_apply_eq_sum, erasureKraus]
  · simp [Matrix.sum_apply, conj_apply_eq_sum, erasureKraus]
  · simp only [Matrix.add_apply, Matrix.sum_apply, conj_apply_eq_sum, erasureKraus, Matrix.of_apply,
      Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add, Matrix.fromBlocks_apply₂₂,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ite_true, mul_one]
    rw [Matrix.trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single (k, k)]
    · simp only [ite_true, Matrix.diag_apply]
      linear_combination M k k * hb
    · rintro ⟨a, b⟩ - hab
      by_cases hi : a = k
      · have hj : b ≠ k := fun hj => hab (by rw [hi, hj])
        simp [hj]
      · simp [hi]
    · simp

/-- The erasure channel preserves the trace. -/
theorem sum_erasureKraus {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∑ j, (erasureKraus d p j)ᴴ * erasureKraus d p j = 1 := by
  have ha := sqrt_mul_star (sub_nonneg.2 h1)
  have hb := sqrt_mul_star h0
  rw [Fintype.sum_option]
  ext i j
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    erasureKraus, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_const_zero, mul_zero, add_zero, zero_add, Finset.univ_unique, Finset.sum_singleton,
    Matrix.one_apply]
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp),
    Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    rw [mul_comm, ha, mul_comm, hb]
    push_cast
    ring
  · simp [hij, Ne.symm hij]

/-- **The erasure channel commutes with teleportation corrections:** the correction acts on an
arrived system and leaves the flag alone. -/
theorem isTeleportationCovariant_erasureKraus {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : ι → Matrix (Fin d) (Fin d) ℂ} (hU : IsCompleteUnitaryBasis U) {p : ℝ} (h0 : 0 ≤ p)
    (h1 : p ≤ 1) :
    IsTeleportationCovariant (erasureKraus d p) U
      (fun k => Matrix.fromBlocks (U k) 0 0 (1 : Matrix Unit Unit ℂ)) where
  basis := hU
  unitary k := by
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp [hU.unitary k]
  covariant k M := by
    have htr : (U k * M * (U k)ᴴ).trace = M.trace := by
      rw [Matrix.trace_mul_cycle, hU.unitary, Matrix.one_mul]
    rw [channelOut_erasureKraus h0 h1, channelOut_erasureKraus h0 h1, htr,
      Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp

/-- The pure states in the Choi state of the qubit erasure channel: the Bell states `Φ⁺`, `Φ⁻` and
the two basis states next to the flag. -/
private noncomputable def erasureVec : Bool ⊕ Fin 2 → Fin 2 × (Fin 2 ⊕ Unit) → ℂ
  | Sum.inl b, (i, Sum.inl j) => if i = j then
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if b ∧ i = 1 then -1 else 1) else 0
  | Sum.inr k, (i, Sum.inr _) => if i = k then 1 else 0
  | _, _ => 0

/-- **The relative entropy of entanglement of the Choi state of the qubit erasure channel** is at
most `(1 - p) ln 2` nats. The separable state is the Choi state with the Bell state replaced by
`½ (|00⟩⟨00| + |11⟩⟨11|)`. -/
theorem relEntEntanglement_choiState_erasureKraus_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {J : MState (Fin 2 × (Fin 2 ⊕ Unit))} (hJ : J.m = choiState (erasureKraus 2 p)) :
    relEntEntanglement J ≤ ENNReal.ofReal ((1 - p) * Real.log 2) := by
  have hq : 0 ≤ 1 - p := sub_nonneg.2 h1
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    have h := sqrt_inv_sq 2
    push_cast at h
    exact h
  have h3 : (starRingEnd ℂ) ((Real.sqrt 2 : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  let a : Bool ⊕ Fin 2 → ℝ := Sum.elim (fun b => if b then 0 else 1 - p) fun _ => p / 2
  let s : Bool ⊕ Fin 2 → ℝ := Sum.elim (fun _ => (1 - p) / 2) fun _ => p / 2
  let P : Fin 2 × Bool → Matrix (Fin 2) (Fin 2) ℂ := fun q =>
    ((if q.2 then p / 2 else (1 - p) / 2 : ℝ) : ℂ) • Matrix.single q.1 q.1 1
  let Q : Fin 2 × Bool → Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℂ := fun q =>
    if q.2 then Matrix.single (Sum.inr ()) (Sum.inr ()) 1
    else Matrix.single (Sum.inl q.1) (Sum.inl q.1) 1
  have hsingle : ∀ {n : Type} [Fintype n] [DecidableEq n] (i : n),
      (Matrix.single i i (1 : ℂ)).PosSemidef := by
    intro n _ _ i
    have h := Matrix.posSemidef_conjTranspose_mul_self (Matrix.single i i (1 : ℂ))
    simpa using h
  have hP : ∀ q, (P q).PosSemidef := fun q => (hsingle q.1).smul (Complex.zero_le_real.2 (by
    split_ifs <;> linarith))
  have hQ : ∀ q, (Q q).PosSemidef := fun q => by
    simp only [Q]
    split_ifs
    · exact hsingle _
    · exact hsingle _
  have hd : IsDensityOperator (∑ q, P q ⊗ₖ Q q) := by
    refine ⟨Matrix.posSemidef_sum _ fun q _ => (hP q).kronecker (hQ q), ?_⟩
    rw [Matrix.trace_sum]
    simp [P, Q, Matrix.trace_kronecker, Fintype.sum_prod_type, Matrix.trace_single_eq_same]
    ring
  have hJ' : J.m = ∑ i, (a i : ℂ) • Matrix.vecMulVec (erasureVec i) (star (erasureVec i)) := by
    rw [hJ]
    ext ⟨i, j | j⟩ ⟨k, l | l⟩
    · rw [choiState, Matrix.of_apply, channelOut_erasureKraus h0 h1]
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        simp [a, erasureVec, Matrix.sum_apply, Matrix.vecMulVec_apply, h3, h2] <;> ring
    · simp [choiState, channelOut_erasureKraus h0 h1, a, erasureVec, Matrix.sum_apply,
        Matrix.vecMulVec_apply]
    · simp [choiState, channelOut_erasureKraus h0 h1, a, erasureVec, Matrix.sum_apply,
        Matrix.vecMulVec_apply]
    · rw [choiState, Matrix.of_apply, channelOut_erasureKraus h0 h1]
      fin_cases i <;> fin_cases k <;>
        simp [a, erasureVec, Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.trace] <;> ring
  have hσ : ∑ q, P q ⊗ₖ Q q =
      ∑ i, (s i : ℂ) • Matrix.vecMulVec (erasureVec i) (star (erasureVec i)) := by
    ext ⟨i, j | j⟩ ⟨k, l | l⟩
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        simp [P, Q, s, erasureVec, Matrix.sum_apply, Matrix.vecMulVec_apply, h3, h2,
          Fintype.sum_prod_type, Matrix.single_apply] <;> ring
    · simp [P, Q, s, erasureVec, Matrix.sum_apply, Matrix.vecMulVec_apply, Fintype.sum_prod_type,
        Matrix.single_apply]
    · simp [P, Q, s, erasureVec, Matrix.sum_apply, Matrix.vecMulVec_apply, Fintype.sum_prod_type,
        Matrix.single_apply]
    · fin_cases i <;> fin_cases k <;>
        simp [P, Q, s, erasureVec, Matrix.sum_apply, Matrix.vecMulVec_apply, Fintype.sum_prod_type,
          Matrix.single_apply]
  have hv : ∀ i, ∑ x, star (erasureVec i x) * erasureVec i x = 1 := by
    rintro (b | k)
    · have h4 : (2 : ℂ)⁻¹ + 2⁻¹ = 1 := by norm_num
      cases b <;> simp [erasureVec, Fintype.sum_prod_type, Fin.sum_univ_two, h3, h2, h4]
    · fin_cases k <;> simp [erasureVec, Fintype.sum_prod_type]
  have ha0 : ∀ i, 0 ≤ a i := by
    rintro (b | k)
    · cases b <;> simp [a, hq]
    · simp only [a, Sum.elim_inr]; linarith
  have hs0 : ∀ i, 0 ≤ s i := by
    rintro (b | k)
    · simp only [s, Sum.elim_inl]; linarith
    · simp only [s, Sum.elim_inr]; linarith
  have ha1 : ∑ i, a i = 1 := by
    simp only [a, Fintype.sum_sum_type, Fintype.sum_bool, Fin.sum_univ_two, Sum.elim_inl,
      Sum.elim_inr, ite_true, Bool.false_eq_true, ite_false]
    ring
  have hs1 : ∑ i, s i = 1 := by
    simp only [s, Fintype.sum_sum_type, Fintype.sum_bool, Fin.sum_univ_two, Sum.elim_inl,
      Sum.elim_inr]
    ring
  have hac : ∀ i, s i = 0 → a i = 0 := by
    rintro (b | k) h
    · simp only [s, Sum.elim_inl] at h
      cases b
      · simp only [a, Sum.elim_inl, Bool.false_eq_true, ite_false]
        linarith
      · simp [a]
    · exact h
  refine (relEntEntanglement_le_of_separable
    (isSeparable_of_sum_kronecker hP hQ (toMState_m _ hd))).trans ?_
  refine (qRelativeEnt_mixture_le hv ha0 ha1 hs0 hs1 hac hJ'
    ((toMState_m _ hd).trans hσ)).trans (le_of_eq ?_)
  congr 1
  rw [Fintype.sum_sum_type]
  simp only [a, s, Sum.elim_inl, Sum.elim_inr, sub_self, mul_zero, Finset.sum_const_zero, add_zero,
    Fintype.sum_bool, ite_true, zero_mul, zero_add, Bool.false_eq_true, ite_false]
  by_cases hp : 1 - p = 0
  · simp [hp]
  · rw [Real.log_div hp two_ne_zero]
    ring

end Erasure

/-! ## From the relative entropy of entanglement to the fidelity -/

section Test

variable {K : ℕ}

/-- The two definitions of the maximally entangled state in the library agree. -/
theorem maxEntState_eq_maxEntangled (K : ℕ) : maxEntState K = maxEntangled K := by
  ext p q
  simp only [maxEntState, maxEntangled, omegaVec, Matrix.of_apply, Matrix.smul_apply,
    Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, Matrix.conjTranspose_apply,
    smul_eq_mul]
  by_cases h1 : p.1 = p.2 <;> by_cases h2 : q.1 = q.2 <;> simp [h1, h2]

/-- **A separable state has overlap at most `1/K` with the maximally entangled state** of
dimension `K`. -/
theorem overlap_le_of_isSeparable {σ : MState (Fin K × Fin K)} (hσ : σ.IsSeparable) :
    (maxEntState K * σ.m).trace.re ≤ 1 / K := by
  obtain ⟨n, p, α, β, hp, hs, h⟩ := exists_mixture_of_isSeparable hσ
  rw [maxEntState_eq_maxEntangled]
  exact maxEntangledOverlap_le_of_isSeparableState ⟨n, p, fun i => (α i).m, fun i => (β i).m, hp,
    hs, fun i => ⟨(α i).psd, (α i).tr'⟩, fun i => ⟨(β i).psd, (β i).tr'⟩, h⟩

/-- The law of a two-outcome test with probability `x` of success. -/
private noncomputable def testLaw (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : ProbDistribution Bool :=
  ProbDistribution.mk' (fun b => if b then x else 1 - x)
    (fun b => by split_ifs <;> linarith) (by simp)

/-- The real inequality behind the test: `F ln K - h(F) ≤ d(F‖s)` for `s ≤ 1/K`. -/
private theorem test_bound {F s : ℝ} (hK : 1 ≤ K) (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1 / K) (h1 : s = 0 → F = 0) :
    F * Real.log K - Real.binEntropy F ≤
      F * (Real.log F - Real.log s) + (1 - F) * (Real.log (1 - F) - Real.log (1 - s)) := by
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hs2 : s ≤ 1 := hs1.trans (by rw [div_le_one (by linarith)]; exact hKR)
  have h2 : Real.log (1 - s) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have h3 : F * Real.log K ≤ F * -Real.log s := by
    rcases hs0.eq_or_lt with h | h
    · rw [h1 h.symm, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ hF0
      have h4 := Real.log_le_log h hs1
      rw [one_div, Real.log_inv] at h4
      linarith
  have h5 : 0 ≤ (1 - F) * -Real.log (1 - s) := mul_nonneg (by linarith) (by linarith)
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  linarith

/-- **From fidelity to relative entropy of entanglement.** If a state has overlap `F` with the
maximally entangled state of dimension `K`, then `F ln K - h(F) ≤ E_R(ω)`. The proof applies data
processing to the two-outcome test `{Φ_K, 1 - Φ_K}`. -/
theorem overlap_log_sub_binEntropy_le_relEntEntanglement [NeZero K]
    (ω : MState (Fin K × Fin K)) :
    ENNReal.ofReal ((maxEntState K * ω.m).trace.re * Real.log K -
      Real.binEntropy (maxEntState K * ω.m).trace.re) ≤ relEntEntanglement ω := by
  set Φ := maxEntState K with hΦ
  have hΦ2 : Φ * Φ = Φ := by
    rw [hΦ, maxEntState_eq_maxEntangled, maxEntangled_projector]
  have hΦd : IsDensityOperator Φ := by
    rw [hΦ, maxEntState_eq_maxEntangled]
    exact isDensityOperator_maxEntangled
  have hΦH : Φᴴ = Φ := hΦd.1.isHermitian.eq
  let T : Bool → Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ := fun b => if b then Φ else 1 - Φ
  have hTH : ∀ b, (T b)ᴴ = T b := fun b => by
    cases b <;> simp [T, hΦH]
  have hT2 : ∀ b, T b * T b = T b := fun b => by
    cases b
    · simp [T, Matrix.sub_mul, Matrix.mul_sub, hΦ2]
    · simp [T, hΦ2]
  have hT1 : T true + T false = 1 := by simp [T]
  let W : Bool × (Fin K × Fin K) → Matrix Bool (Fin K × Fin K) ℂ := fun q =>
    Matrix.of fun b x => if b = q.1 then T q.1 q.2 x else 0
  have hW : ∑ q, (W q)ᴴ * W q = 1 := by
    have h1 : ∑ q, (W q)ᴴ * W q = (T true)ᴴ * T true + (T false)ᴴ * T false := by
      ext x y
      simp only [W, Matrix.sum_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type (α₁ := Bool),
        Fintype.sum_bool]
      simp
    rw [h1, hTH, hTH, hT2, hT2, hT1]
  have htest : ∀ τ : MState (Fin K × Fin K), 0 ≤ (Φ * τ.m).trace.re ∧ (Φ * τ.m).trace.re ≤ 1 := by
    intro τ
    have h1 : ∀ b, 0 ≤ (T b * τ.m).trace.re := fun b => by
      have h2 := (τ.psd.mul_mul_conjTranspose_same (T b)).trace_nonneg
      rw [Matrix.trace_mul_cycle, hTH, hT2] at h2
      exact (Complex.nonneg_iff.1 h2).1
    have h3 : (T true * τ.m).trace.re + (T false * τ.m).trace.re = 1 := by
      rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul, hT1, Matrix.one_mul, τ.tr',
        Complex.one_re]
    have h4 := h1 true
    have h5 := h1 false
    simp only [T, ite_true] at h3 h4
    exact ⟨h4, by linarith⟩
  have hout : ∀ τ : MState (Fin K × Fin K),
      (MState.ofClassical (testLaw _ (htest τ).1 (htest τ).2)).m =
        ∑ q, W q * τ.m * (W q)ᴴ := by
    intro τ
    have h1 : (MState.ofClassical (testLaw _ (htest τ).1 (htest τ).2)).m =
        Matrix.diagonal fun b : Bool => ((if b then (Φ * τ.m).trace.re else
          1 - (Φ * τ.m).trace.re : ℝ) : ℂ) := rfl
    have h2 : ∀ b, ((T b * τ.m).trace.re : ℂ) = (T b * τ.m).trace := by
      intro b
      have h3 := (τ.psd.mul_mul_conjTranspose_same (T b)).trace_nonneg
      rw [Matrix.trace_mul_cycle, hTH, hT2] at h3
      exact Complex.ext rfl (Complex.nonneg_iff.1 h3).2
    have h4 : ∀ b, ((if b then (Φ * τ.m).trace.re else 1 - (Φ * τ.m).trace.re : ℝ) : ℂ) =
        (T b * τ.m).trace := by
      intro b
      rw [← h2 b]
      cases b
      · simp [T, Matrix.sub_mul, τ.tr']
      · simp [T]
    rw [h1]
    ext b c
    rw [Matrix.sum_apply]
    have h5 : ∀ q, (W q * τ.m * (W q)ᴴ) b c =
        if b = q.1 ∧ c = q.1 then (T q.1 * τ.m * (T q.1)ᴴ) q.2 q.2 else 0 := by
      intro q
      rw [conj_apply_eq_sum, conj_apply_eq_sum]
      by_cases hb : b = q.1 <;> by_cases hc : c = q.1 <;> simp [W, hb, hc]
    simp only [h5, Fintype.sum_prod_type (α₁ := Bool)]
    by_cases hbc : b = c
    · subst hbc
      rw [Matrix.diagonal_apply_eq, h4 b, Finset.sum_eq_single b (fun e _ he => by
        simp [Ne.symm he]) (by simp)]
      simp only [and_self, ite_true]
      have h6 : (T b * τ.m * (T b)ᴴ).trace = (T b * τ.m).trace := by
        rw [Matrix.trace_mul_cycle, hTH, hT2]
      rw [← h6]
      rfl
    · rw [Matrix.diagonal_apply_ne _ hbc]
      refine (Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun x _ => ?_).symm
      rw [ite_eq_right]
      rintro ⟨rfl, rfl⟩
      exact hbc rfl
  refine le_iInf₂ fun σ hσ => ?_
  refine le_trans ?_ (qRelativeEnt_kraus_le hW (hout ω) (hout σ))
  by_cases hker : (MState.ofClassical (testLaw _ (htest σ).1 (htest σ).2)).M.ker ≤
      (MState.ofClassical (testLaw _ (htest ω).1 (htest ω).2)).M.ker
  · have hac := (ker_le_iff _ _).1 hker
    rw [qRelativeEnt_ofClassical hac]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Fintype.sum_bool]
    exact test_bound (Nat.one_le_iff_ne_zero.2 (NeZero.ne K)) (htest ω).1 (htest ω).2 (htest σ).1
      (overlap_le_of_isSeparable hσ) (hac true)
  · rw [qRelativeEnt_eq_top_iff.2 hker]
    exact le_top

/-- **The relative entropy of entanglement of a Bell state is `ln 2`.** This sharpens
`relEntEntanglement_MES_le_log_four`. -/
theorem relEntEntanglement_bellPair {J : MState (Fin 2 × Fin 2)} (hJ : J.m = maxEntState 2) :
    relEntEntanglement J = ENNReal.ofReal (Real.log 2) := by
  have hd : IsDensityOperator (maxEntState 2) := by
    rw [maxEntState_eq_maxEntangled]
    exact isDensityOperator_maxEntangled
  apply le_antisymm
  · have h0 : ∀ i, 0 ≤ (![1, 0, 0, 0] : Fin 4 → ℝ) i := by
      intro i; fin_cases i <;> simp
    have h1 : J.m = choiState (pauliKraus ![1, 0, 0, 0]) := by
      rw [hJ, choiState_pauliKraus h0]
      ext ⟨a, b⟩ ⟨c, d⟩
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        simp [maxEntState, bellDiagState, Fin.sum_univ_four, bellBlock_apply, pauliOp]
    have h2 := relEntEntanglement_choiState_pauliKraus_le h0 (by simp [Fin.sum_univ_four]) 0 h1
    simpa using h2
  · have h1 := overlap_log_sub_binEntropy_le_relEntEntanglement J
    have h2 : maxEntState 2 * maxEntState 2 = maxEntState 2 := by
      rw [maxEntState_eq_maxEntangled, maxEntangled_projector]
    rw [hJ, h2, hd.2] at h1
    simpa using h1

end Test

/-! ## Adaptive protocols -/

section Protocol

variable {d : ℕ} {Y κ ι : Type} [Fintype Y] [DecidableEq Y] [Fintype κ] [Fintype ι]
  [DecidableEq ι]

/-- **States reached by an adaptive protocol** with `n` uses of the channel with Kraus operators
`E`. The two parties start with a separable state. Between the uses they apply any map with product
Kraus operators, in particular any local operations with messages in both directions and any finite
number of rounds (see `ProductKraus.lean`). In one use the first party sends a system `ℂᵈ` of its
choice and the second party keeps the output next to what it already holds. The systems of the
two parties may change from step to step. -/
inductive AdaptiveReach (E : κ → Matrix Y (Fin d) ℂ) : ℕ → ∀ {A B : Type} [Fintype A]
    [DecidableEq A] [Fintype B] [DecidableEq B], MState (A × B) → Prop
  /-- A separable state is available without any use of the channel. -/
  | start {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      {σ : MState (A × B)} (hσ : σ.IsSeparable) : AdaptiveReach E 0 σ
  /-- A map with product Kraus operators costs no use. -/
  | locc {n : ℕ} {A B A' B' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B'] {ρ : MState (A × B)}
      {ω : MState (A' × B')} {Λ : Matrix (A × B) (A × B) ℂ → Matrix (A' × B') (A' × B') ℂ}
      (h : AdaptiveReach E n ρ) (hΛ : IsProductKrausMap Λ) (hω : ω.m = Λ ρ.m) :
      AdaptiveReach E n ω
  /-- One use of the channel. -/
  | use {n : ℕ} {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      {ρ : MState ((A × Fin d) × B)} {ω : MState (A × (B × Y))} (h : AdaptiveReach E n ρ)
      (hω : ω.m = channelUse E ρ.m) : AdaptiveReach E (n + 1) ω

omit [Fintype ι] [DecidableEq ι] in
/-- **The Choi state is reached with one use:** the first party prepares a maximally entangled pair
and sends one half. So the class `AdaptiveReach` contains entangled states for every channel whose
Choi state is entangled. The second party's own system is trivial here. -/
theorem exists_adaptiveReach_choiState [NeZero d] {E : κ → Matrix Y (Fin d) ℂ}
    (hE : ∑ j, (E j)ᴴ * E j = 1) :
    ∃ ω : MState (Fin d × (Unit × Y)), AdaptiveReach E 1 ω ∧
      ∀ p q, ω.m p q = choiState E (p.1, p.2.2) (q.1, q.2.2) := by
  let σ : MState ((Fin d × Fin d) × Unit) :=
    toMState (maxEntangled d) isDensityOperator_maxEntangled ⊗ᴹ MState.uniform
  have hσ : σ.IsSeparable := MState.IsSeparable_prod _ _
  have hd := isDensityOperator_channelUse (ρ := σ.m) hE ⟨σ.psd, σ.tr'⟩
  refine ⟨toMState _ hd, (AdaptiveReach.start hσ).use (toMState_m _ hd), fun p q => ?_⟩
  have h1 : sendBlock σ.m (p.1, p.2.1) (q.1, q.2.1) =
      (d : ℂ)⁻¹ • Matrix.single p.1 q.1 1 := by
    have h2 : (MState.uniform : MState Unit).m = 1 := by
      ext a b
      have h3 := (MState.uniform : MState Unit).tr'
      rw [Matrix.trace, Fintype.sum_unique] at h3
      exact h3
    ext x y
    change maxEntangled d (p.1, x) (q.1, y) * (MState.uniform : MState Unit).m _ _ = _
    rw [h2]
    simp only [maxEntangled, omegaVec, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.single_apply, Finset.univ_unique, Finset.sum_singleton]
    by_cases h3 : p.1 = x <;> by_cases h4 : q.1 = y <;> simp [h3, h4]
  rw [toMState_m, channelUse_apply, h1, choiState, Matrix.of_apply]
  simp only [channelOut, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, Matrix.smul_apply,
    smul_eq_mul]

/-- **After `n` uses the relative entropy of entanglement is at most `n E_R(J)`,** where `J` is the
Choi state of a channel that commutes with teleportation corrections. -/
theorem AdaptiveReach.relEntEntanglement_le [NeZero d] {E : κ → Matrix Y (Fin d) ℂ}
    {U : ι → Matrix (Fin d) (Fin d) ℂ} {C : ι → Matrix Y Y ℂ}
    (hE : IsTeleportationCovariant E U C) {J : MState (Fin d × Y)} (hJ : J.m = choiState E)
    {n : ℕ} {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {ρ : MState (A × B)} (h : AdaptiveReach E n ρ) :
    relEntEntanglement ρ ≤ n * relEntEntanglement J := by
  induction h with
  | start hσ => rw [relEntEntanglement_eq_zero_of_isSeparable hσ]; exact zero_le
  | locc h hΛ hω ih => exact (hΛ.relEntEntanglement_le hω).trans ih
  | use h hω ih =>
    refine (relEntEntanglement_channelUse_le hE hJ hω).trans ?_
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add_left ih _

/-- **Rate bound for adaptive protocols, general form.** Let `c` be an upper bound in nats of the
relative entropy of entanglement of the Choi state. If `n` uses give a state with overlap `F` with
the maximally entangled state of dimension `K`, then `F log₂ K ≤ n c / ln 2 + 1`. -/
theorem AdaptiveReach.overlap_mul_logb_le [NeZero d] {E : κ → Matrix Y (Fin d) ℂ}
    {U : ι → Matrix (Fin d) (Fin d) ℂ} {C : ι → Matrix Y Y ℂ}
    (hE : IsTeleportationCovariant E U C) {J : MState (Fin d × Y)} (hJ : J.m = choiState E)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : relEntEntanglement J ≤ ENNReal.ofReal c)
    {n K : ℕ} [NeZero K] {ω : MState (Fin K × Fin K)} (h : AdaptiveReach E n ω) :
    (maxEntState K * ω.m).trace.re * Real.logb 2 K ≤ n * (c / Real.log 2) + 1 := by
  have h1 : ENNReal.ofReal ((maxEntState K * ω.m).trace.re * Real.log K -
      Real.binEntropy (maxEntState K * ω.m).trace.re) ≤ ENNReal.ofReal (n * c) := by
    refine (overlap_log_sub_binEntropy_le_relEntEntanglement ω).trans
      ((h.relEntEntanglement_le hE hJ).trans ?_)
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
    exact mul_le_mul_right hc _
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg n) hc0)] at h1
  have h2 := Real.binEntropy_le_log_two (p := (maxEntState K * ω.m).trace.re)
  have h3 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Real.logb, mul_div_assoc', mul_div_assoc', ← sub_le_iff_le_add, ← div_self h3.ne', ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) h3.le

/-- **Ceiling for depolarizing noise.** A qubit suffers `X`, `Y` or `Z` with probability `p/3` each.
If an adaptive protocol with `n` uses of this channel, and any local operations and messages in both
directions between the uses, gives a state with overlap `F` with the maximally entangled state of
dimension `K`, then `F log₂ K ≤ n (1 - H₂(p)) + 1`, where `1 - H₂(p)` is `HashingRates.ceiling p`.
The bound holds for every `p` and decreases in `p` for `p ≤ 1/2`, the range of interest. For
`p > 1/2` it rises again and is weak: there the Choi state is separable and the sharper bound is
`AdaptiveReach.pauli_le_one`. -/
theorem AdaptiveReach.depolarizing_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {n K : ℕ} [NeZero K]
    {ω : MState (Fin K × Fin K)}
    (h : AdaptiveReach (pauliKraus ![1 - p, p / 3, p / 3, p / 3]) n ω) :
    (maxEntState K * ω.m).trace.re * Real.logb 2 K ≤ n * HashingRates.ceiling p + 1 := by
  have hp0 : ∀ i, 0 ≤ (![1 - p, p / 3, p / 3, p / 3] : Fin 4 → ℝ) i := by
    intro i; fin_cases i <;> simp <;> linarith
  have hp1 : ∑ i, (![1 - p, p / 3, p / 3, p / 3] : Fin 4 → ℝ) i = 1 := by
    simp [Fin.sum_univ_four]; ring
  have hJ := isDensityOperator_choiState (isKrausChannel_pauliKraus hp0 hp1)
  have h2 := h.overlap_mul_logb_le (isTeleportationCovariant_pauliKraus _) (toMState_m _ hJ)
    (sub_nonneg.2 Real.binEntropy_le_log_two)
    (relEntEntanglement_choiState_pauliKraus_le hp0 hp1 0 (toMState_m _ hJ))
  have h3 : (Real.log 2 - Real.binEntropy ((![1 - p, p / 3, p / 3, p / 3] : Fin 4 → ℝ) 0)) /
      Real.log 2 = HashingRates.ceiling p := by
    have h4 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    rw [HashingRates.ceiling, sub_div, div_self h4, Matrix.cons_val_zero,
      Real.binEntropy_one_sub]
  rwa [h3] at h2

/-- **No growth with the number of uses when no weight exceeds `1/2`.** An adaptive protocol with
any number of uses of such a Pauli channel satisfies `F log₂ K ≤ 1`. -/
theorem AdaptiveReach.pauli_le_one {p : Fin 4 → ℝ} (h0 : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hmax : ∀ i, p i ≤ 1 / 2) {n K : ℕ} [NeZero K] {ω : MState (Fin K × Fin K)}
    (h : AdaptiveReach (pauliKraus p) n ω) :
    (maxEntState K * ω.m).trace.re * Real.logb 2 K ≤ 1 := by
  have hJ := isDensityOperator_choiState (isKrausChannel_pauliKraus h0 hsum)
  have h2 := h.overlap_mul_logb_le (isTeleportationCovariant_pauliKraus _) (toMState_m _ hJ) le_rfl
    ((relEntEntanglement_choiState_pauliKraus_eq_zero h0 hsum hmax (toMState_m _ hJ)).le.trans
      zero_le)
  rwa [zero_div, mul_zero, zero_add] at h2

/-- **Ceiling for dephasing noise.** With a phase flip of probability `p` the bound is
`F log₂ K ≤ n (1 - H₂(p)) + 1` for every adaptive protocol with `n` uses. -/
theorem AdaptiveReach.dephasing_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {n K : ℕ} [NeZero K]
    {ω : MState (Fin K × Fin K)} (h : AdaptiveReach (pauliKraus ![1 - p, 0, 0, p]) n ω) :
    (maxEntState K * ω.m).trace.re * Real.logb 2 K ≤ n * HashingRates.ceiling p + 1 := by
  have hp0 : ∀ i, 0 ≤ (![1 - p, 0, 0, p] : Fin 4 → ℝ) i := by
    intro i; fin_cases i <;> simp <;> linarith
  have hp1 : ∑ i, (![1 - p, 0, 0, p] : Fin 4 → ℝ) i = 1 := by
    simp [Fin.sum_univ_four]
  have hJ := isDensityOperator_choiState (isKrausChannel_pauliKraus hp0 hp1)
  have h2 := h.overlap_mul_logb_le (isTeleportationCovariant_pauliKraus _) (toMState_m _ hJ)
    (sub_nonneg.2 Real.binEntropy_le_log_two)
    (relEntEntanglement_choiState_pauliKraus_le hp0 hp1 0 (toMState_m _ hJ))
  have h3 : (Real.log 2 - Real.binEntropy ((![1 - p, 0, 0, p] : Fin 4 → ℝ) 0)) /
      Real.log 2 = HashingRates.ceiling p := by
    have h4 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    rw [HashingRates.ceiling, sub_div, div_self h4, Matrix.cons_val_zero,
      Real.binEntropy_one_sub]
  rwa [h3] at h2

/-- **Ceiling for the erasure channel.** For the qubit erasure channel with erasure probability `p`
every adaptive protocol with `n` uses satisfies `F log₂ K ≤ n (1 - p) + 1`, where `1 - p` is
`erasureBound p`. -/
theorem AdaptiveReach.erasure_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {n K : ℕ} [NeZero K]
    {ω : MState (Fin K × Fin K)} (h : AdaptiveReach (erasureKraus 2 p) n ω) :
    (maxEntState K * ω.m).trace.re * Real.logb 2 K ≤ n * erasureBound p + 1 := by
  have hJ := isDensityOperator_choiState (sum_erasureKraus (d := 2) h0 h1)
  have h4 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h2 := h.overlap_mul_logb_le
    (isTeleportationCovariant_erasureKraus pauliUEB_isCompleteUnitaryBasis h0 h1)
    (toMState_m _ hJ) (mul_nonneg (sub_nonneg.2 h1) h4.le)
    (relEntEntanglement_choiState_erasureKraus_le h0 h1 (toMState_m _ hJ))
  rwa [mul_div_cancel_right₀ _ h4.ne'] at h2

/-- From the bounds for `n` uses to the rate: if `F n log₂ K n ≤ n c + 1` for all `n`, the overlaps
`F n` tend to one and the output dimension is at least `2^(n R)`, then `R ≤ c`. -/
theorem rate_le_of_overlap_tendsto_one {F : ℕ → ℝ} {K : ℕ → ℕ} {c R : ℝ}
    (hF : Filter.Tendsto F Filter.atTop (nhds 1))
    (hK : ∀ n : ℕ, (2 : ℝ) ^ (n * R) ≤ K n)
    (h : ∀ n, F n * Real.logb 2 (K n) ≤ n * c + 1) : R ≤ c := by
  have h1 : Filter.Tendsto (fun n : ℕ => F n * R) Filter.atTop (nhds R) := by
    simpa using hF.mul_const R
  have h2 : Filter.Tendsto (fun n : ℕ => c + 1 / (n : ℝ)) Filter.atTop (nhds c) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [hF.eventually (lt_mem_nhds zero_lt_one), Filter.eventually_gt_atTop 0]
    with n hn hn0
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have h3 : n * R ≤ Real.logb 2 (K n) := by
    have h4 : (0 : ℝ) < (2 : ℝ) ^ (n * R) := by positivity
    have h5 := Real.logb_le_logb_of_le one_lt_two h4 (hK n)
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h5
  have h6 : n * (F n * R) ≤ n * (c + 1 / n) := by
    calc n * (F n * R) = F n * (n * R) := by ring
      _ ≤ F n * Real.logb 2 (K n) := mul_le_mul_of_nonneg_left h3 hn.le
      _ ≤ n * c + 1 := h n
      _ = n * (c + 1 / n) := by field_simp
  exact le_of_mul_le_mul_left h6 hnR

/-- **No adaptive protocol over depolarizing noise has a rate above `1 - H₂(p)`** bits per use, if
its fidelity tends to one (Pirandola, Laurenza, Ottaviani and Banchi 2017). For `p ≥ 1/2` the value
is weak, see `depolarizing_rate_nonpos`. -/
theorem depolarizing_rate_le_ceiling {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {K : ℕ → ℕ}
    [∀ n, NeZero (K n)] {ω : ∀ n, MState (Fin (K n) × Fin (K n))}
    (h : ∀ n, AdaptiveReach (pauliKraus ![1 - p, p / 3, p / 3, p / 3]) n (ω n)) {R : ℝ}
    (hK : ∀ n : ℕ, (2 : ℝ) ^ (n * R) ≤ K n)
    (hF : Filter.Tendsto (fun n => (maxEntState (K n) * (ω n).m).trace.re) Filter.atTop (nhds 1)) :
    R ≤ HashingRates.ceiling p :=
  rate_le_of_overlap_tendsto_one hF hK fun n => (h n).depolarizing_le h0 h1

/-- **No positive rate over a Pauli channel in which no weight exceeds `1/2`**, if the fidelity
tends to one. -/
theorem pauli_rate_nonpos {p : Fin 4 → ℝ} (h0 : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hmax : ∀ i, p i ≤ 1 / 2) {K : ℕ → ℕ} [∀ n, NeZero (K n)]
    {ω : ∀ n, MState (Fin (K n) × Fin (K n))} (h : ∀ n, AdaptiveReach (pauliKraus p) n (ω n))
    {R : ℝ} (hK : ∀ n : ℕ, (2 : ℝ) ^ (n * R) ≤ K n)
    (hF : Filter.Tendsto (fun n => (maxEntState (K n) * (ω n).m).trace.re) Filter.atTop (nhds 1)) :
    R ≤ 0 :=
  rate_le_of_overlap_tendsto_one hF hK fun n => by
    rw [mul_zero, zero_add]
    exact (h n).pauli_le_one h0 hsum hmax

/-- **No positive rate over depolarizing noise with `p ≥ 1/2`**, if the fidelity tends to one. -/
theorem depolarizing_rate_nonpos {p : ℝ} (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) {K : ℕ → ℕ}
    [∀ n, NeZero (K n)] {ω : ∀ n, MState (Fin (K n) × Fin (K n))}
    (h : ∀ n, AdaptiveReach (pauliKraus ![1 - p, p / 3, p / 3, p / 3]) n (ω n)) {R : ℝ}
    (hK : ∀ n : ℕ, (2 : ℝ) ^ (n * R) ≤ K n)
    (hF : Filter.Tendsto (fun n => (maxEntState (K n) * (ω n).m).trace.re) Filter.atTop (nhds 1)) :
    R ≤ 0 := by
  refine pauli_rate_nonpos ?_ ?_ ?_ h hK hF
  · intro i; fin_cases i <;> simp <;> linarith
  · rw [Fin.sum_univ_four]
    change 1 - p + p / 3 + p / 3 + p / 3 = 1
    ring
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
    exact ⟨by change 1 - p ≤ 1 / 2; linarith, by change p / 3 ≤ 1 / 2; linarith,
      by change p / 3 ≤ 1 / 2; linarith, by change p / 3 ≤ 1 / 2; linarith⟩

/-- **No adaptive protocol over the qubit erasure channel has a rate above `1 - p`** bits per use,
if its fidelity tends to one (Bennett, DiVincenzo and Smolin 1997). -/
theorem erasure_rate_le_erasureBound {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {K : ℕ → ℕ}
    [∀ n, NeZero (K n)] {ω : ∀ n, MState (Fin (K n) × Fin (K n))}
    (h : ∀ n, AdaptiveReach (erasureKraus 2 p) n (ω n)) {R : ℝ}
    (hK : ∀ n : ℕ, (2 : ℝ) ^ (n * R) ≤ K n)
    (hF : Filter.Tendsto (fun n => (maxEntState (K n) * (ω n).m).trace.re) Filter.atTop (nhds 1)) :
    R ≤ erasureBound p :=
  rate_le_of_overlap_tendsto_one hF hK fun n => (h n).erasure_le h0 h1

end Protocol

end SKEFTHawking.QuantumNetwork
