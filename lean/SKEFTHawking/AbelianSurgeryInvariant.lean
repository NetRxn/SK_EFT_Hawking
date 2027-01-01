import Mathlib
import SKEFTHawking.SurgeryDeterminant
import SKEFTHawking.QuadraticGaussSumEven
import SKEFTHawking.LatticeSignatureCongr
import SKEFTHawking.LatticeSigBlock

/-!
# The U(1) invariant of surgery presentations

For an even positive integer `M` and a symmetric integer `n × n` matrix `B` put

  `Z_M(B) = M^(-n/2) exp(-π i σ(B) / 4) ∑_{x ∈ (ℤ/M)^n} exp(π i xᵀ B x / M)`,

where `σ(B)` is the signature (number of positive minus number of negative
eigenvalues). The matrix `B` may be degenerate. We prove that the summand is well
defined on `(ℤ/M)^n`, that `Z_M` is unchanged under integer congruences by unimodular
matrices (in particular slides and reorderings of the components), and that it is
unchanged under stabilization by ±1. Hence `Z_M` takes equal values on presentations
related by `SurgeryEquivalent`.

References (cited from memory): R. Kirby, Invent. Math. 45 (1978) 35; R. Fenn and
C. Rourke, Topology 18 (1979) 1; H. Murakami, T. Ohtsuki and M. Okada, Osaka J. Math.
29 (1992) 545 for the abelian invariant. The results are standard and no novelty is
claimed.

Not shown: that the surgery moves generate all diffeomorphisms (Kirby's theorem), so
the statements are about presentations and not about manifolds. Non-abelian
invariants need the framed link itself and are not treated.
-/

namespace SKEFTHawking

open Matrix Complex
open scoped Real

/-! ## Signature of degenerate forms -/

section Signature

variable {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] [Module ℝ M₁] [Module ℝ M₂]

/-- The product of the two radicals lies in the radical of the orthogonal sum. -/
theorem radical_prod_radical_le (Q₁ : QuadraticForm ℝ M₁) (Q₂ : QuadraticForm ℝ M₂) :
    Q₁.radical.prod Q₂.radical ≤ (Q₁.prod Q₂).radical := by
  rintro ⟨a, b⟩ ⟨⟨ha, ha'⟩, hb, hb'⟩
  refine ⟨?_, ?_⟩
  · have ha : Q₁ a = 0 := ha
    have hb : Q₂ b = 0 := hb
    simp [QuadraticMap.prod_apply, ha, hb]
  · refine LinearMap.ext fun c => ?_
    have h₁ : QuadraticMap.polar Q₁ a c.1 = 0 := DFunLike.congr_fun ha' c.1
    have h₂ : QuadraticMap.polar Q₂ b c.2 = 0 := DFunLike.congr_fun hb' c.2
    change QuadraticMap.polar (Q₁.prod Q₂) (a, b) c = 0
    rw [QuadraticMap.polar_prod, h₁, h₂, add_zero]

variable [FiniteDimensional ℝ M₁] [FiniteDimensional ℝ M₂]

/-- Both inertia indices are additive over orthogonal sums, with no nondegeneracy
assumption. -/
theorem sigPos_sigNeg_prod (Q₁ : QuadraticForm ℝ M₁) (Q₂ : QuadraticForm ℝ M₂) :
    sigPos (Q₁.prod Q₂) = sigPos Q₁ + sigPos Q₂ ∧
      sigNeg (Q₁.prod Q₂) = sigNeg Q₁ + sigNeg Q₂ := by
  have hr := Submodule.finrank_mono (radical_prod_radical_le Q₁ Q₂)
  rw [finrank_prodSub] at hr
  have d₁ := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q₁)
  have d₂ := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q₂)
  have d := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q₁.prod Q₂)
  rw [Module.finrank_prod] at d
  have hp := le_sigPos_prod Q₁ Q₂
  have hn := le_sigNeg_prod Q₁ Q₂
  omega

end Signature

/-- The signature is additive over block sums of integer matrices, degenerate blocks
included. -/
theorem latticeSig_blockSum {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (B : Matrix (Fin n) (Fin n) ℤ) :
    latticeSig (reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)) =
      latticeSig A + latticeSig B := by
  rw [← latticeSigOf_fin, latticeSigOf_reindex]
  have hmap : (fromBlocks A 0 0 B).map (Int.cast : ℤ → ℝ) =
      fromBlocks (A.map Int.cast) 0 0 (B.map Int.cast) := by
    rw [fromBlocks_map]; simp
  have e : QuadraticMap.Equivalent _ _ :=
    ⟨fromBlocksEquivProd (A.map (Int.cast : ℤ → ℝ)) (B.map (Int.cast : ℤ → ℝ))⟩
  obtain ⟨hp, hn⟩ := sigPos_sigNeg_prod (A.map (Int.cast : ℤ → ℝ)).toQuadraticForm'
    (B.map (Int.cast : ℤ → ℝ)).toQuadraticForm'
  unfold latticeSigOf latticeSig
  rw [hmap, e.sigPos_eq, e.sigNeg_eq, hp, hn]
  push_cast
  ring

/-- The signature of a one-entry matrix is the sign of its entry. -/
theorem latticeSig_fin_one (p : ℤ) : latticeSig !![p] = p.sign := by
  have hpos : ∀ q : ℤ, 0 < q → latticeSig !![q] = 1 := by
    intro q hq
    refine latticeSig_of_posDef _ ?_
    have : (!![q] : Matrix (Fin 1) (Fin 1) ℤ).map (Int.cast : ℤ → ℝ) =
        diagonal fun _ => (q : ℝ) := by
      ext a b; fin_cases a; fin_cases b; simp
    rw [this]
    exact PosDef.diagonal fun _ => by exact_mod_cast hq
  have hneg : latticeSig !![-p] = -latticeSig !![p] := by
    rw [← latticeSig_neg]; congr 1; ext a b; fin_cases a; fin_cases b; simp
  rcases lt_trichotomy p 0 with h | rfl | h
  · have := hpos (-p) (by omega)
    rw [Int.sign_eq_neg_one_of_neg h]; omega
  · rw [neg_zero] at hneg
    rw [Int.sign_zero]; omega
  · rw [hpos p h, Int.sign_eq_one_of_pos h]

/-! ## The quadratic phase on `(ℤ/M)^n` -/

/-- The phase `exp(π i xᵀ B x / M)`, evaluated on the representatives `0, …, M - 1`. By
`abelianSurgeryPhase_intCast` any integer representatives give the same value when `M`
is even and `B` is symmetric. -/
noncomputable def abelianSurgeryPhase (M : ℕ) {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (x : Fin n → ZMod M) : ℂ :=
  cexp (π * I * (((fun i => ((x i).val : ℤ)) ⬝ᵥ B *ᵥ fun i => ((x i).val : ℤ) : ℤ) : ℂ) / M)

/-- **The phase is well defined on `(ℤ/M)^n`** for even `M` and symmetric `B`: every
integer representative `z` computes it. -/
theorem abelianSurgeryPhase_intCast {M : ℕ} [NeZero M] (hM : Even M) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.IsSymm) (z : Fin n → ℤ) :
    abelianSurgeryPhase M B (fun i => (z i : ZMod M)) =
      cexp (π * I * ((z ⬝ᵥ B *ᵥ z : ℤ) : ℂ) / M) := by
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  obtain ⟨k, hk⟩ := hM
  set r : Fin n → ℤ := fun i => z i % M with hr
  set w : Fin n → ℤ := fun i => z i / M with hw
  have hval : (fun i => (((z i : ZMod M)).val : ℤ)) = r := by
    funext i; exact ZMod.val_intCast (z i)
  have hz : z = r + (M : ℤ) • w := by
    funext i
    simp only [hr, hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (Int.emod_add_mul_ediv (z i) M).symm
  have hsymm : r ⬝ᵥ B *ᵥ w = w ⬝ᵥ B *ᵥ r := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hB.eq, dotProduct_comm]
  have hq : z ⬝ᵥ B *ᵥ z = r ⬝ᵥ B *ᵥ r + 2 * M * (w ⬝ᵥ B *ᵥ r) +
      M ^ 2 * (w ⬝ᵥ B *ᵥ w) := by
    rw [hz]
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hsymm]
    ring
  unfold abelianSurgeryPhase
  rw [hval, hq, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(w ⬝ᵥ B *ᵥ r + k * (w ⬝ᵥ B *ᵥ w)), ?_⟩
  have hk' : (M : ℂ) = k + k := by exact_mod_cast hk
  push_cast
  field_simp
  linear_combination (-(M : ℂ) * ((w ⬝ᵥ B *ᵥ w : ℤ) : ℂ)) * hk'

/-- The unnormalized sum `∑_{x ∈ (ℤ/M)^n} exp(π i xᵀ B x / M)`. -/
noncomputable def abelianSurgerySum (M : ℕ) [NeZero M] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℤ) : ℂ :=
  ∑ x : Fin n → ZMod M, abelianSurgeryPhase M B x

/-- The sum is invariant under congruence by a unimodular integer matrix. -/
theorem abelianSurgerySum_congr {M : ℕ} [NeZero M] (hM : Even M) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.IsSymm) {P : Matrix (Fin n) (Fin n) ℤ}
    (hP : IsUnit P.det) :
    abelianSurgerySum M (P * B * Pᵀ) = abelianSurgerySum M B := by
  have hB' : (P * B * Pᵀ).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hB.eq, Matrix.mul_assoc]
  set Q : Matrix (Fin n) (Fin n) (ZMod M) := (Int.castRingHom (ZMod M)).mapMatrix Pᵀ with hQ
  have hQdet : IsUnit Q.det := by
    rw [hQ, ← RingHom.map_det, det_transpose]
    exact hP.map _
  let _ : Invertible Q := invertibleOfIsUnitDet Q hQdet
  refine Fintype.sum_equiv (Q.toLinearEquiv' inferInstance).toEquiv _ _ fun x => ?_
  obtain ⟨z, rfl⟩ : ∃ z : Fin n → ℤ, x = fun i => (z i : ZMod M) :=
    ⟨fun i => ((x i).val : ℤ), by funext i; simp⟩
  have hQx : (Q.toLinearEquiv' inferInstance).toEquiv (fun i => (z i : ZMod M)) =
      fun i => (((Pᵀ *ᵥ z) i : ℤ) : ZMod M) := by
    funext i
    exact (RingHom.map_mulVec (Int.castRingHom (ZMod M)) Pᵀ z i).symm
  rw [hQx, abelianSurgeryPhase_intCast hM hB, abelianSurgeryPhase_intCast hM hB']
  congr 4
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

/-- The sum is multiplicative over block sums. -/
theorem abelianSurgerySum_blockSum (M : ℕ) [NeZero M] {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℤ) (B : Matrix (Fin n) (Fin n) ℤ) :
    abelianSurgerySum M (reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)) =
      abelianSurgerySum M A * abelianSurgerySum M B := by
  have hq : ∀ (u : Fin m → ℤ) (v : Fin n → ℤ),
      Fin.append u v ⬝ᵥ (reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)) *ᵥ
        Fin.append u v = u ⬝ᵥ A *ᵥ u + v ⬝ᵥ B *ᵥ v := by
    intro u v
    simp [dotProduct, mulVec, Fin.sum_univ_add]
  unfold abelianSurgerySum
  rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type', ← (Fin.appendEquiv m n).sum_comp]
  refine Fintype.sum_congr _ _ fun x => ?_
  have hx : (fun i => ((Fin.append x.1 x.2 i).val : ℤ)) =
      Fin.append (fun i => ((x.1 i).val : ℤ)) fun i => ((x.2 i).val : ℤ) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  change abelianSurgeryPhase M _ (Fin.append x.1 x.2) = _
  unfold abelianSurgeryPhase
  rw [hx, hq, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- For a one-entry matrix the sum is a quadratic Gauss sum. -/
theorem abelianSurgerySum_fin_one (M : ℕ) [NeZero M] (p : ℤ) :
    abelianSurgerySum M !![p] = ∑ r : Fin M, cexp (π * I * (p * (r : ℂ) ^ 2) / M) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod (k + 1))) _
    (fun r : Fin (k + 1) => cexp (π * I * (p * (r : ℂ) ^ 2) / (k + 1 : ℕ))) fun x => ?_
  unfold abelianSurgeryPhase
  have : ((fun i => ((x i).val : ℤ)) ⬝ᵥ !![p] *ᵥ fun i => ((x i).val : ℤ)) =
      p * ((x 0).val : ℤ) ^ 2 := by
    simp [dotProduct, mulVec]; ring
  rw [this]
  push_cast
  rfl

/-! ## The invariant -/

/-- The abelian (U(1)) surgery invariant
`Z_M(B) = M^(-n/2) exp(-π i σ(B) / 4) ∑_{x ∈ (ℤ/M)^n} exp(π i xᵀ B x / M)`. For odd `M` the
value depends on the representatives and is not an invariant. -/
noncomputable def abelianSurgeryInvariant (M : ℕ) [NeZero M] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℤ) : ℂ :=
  (((√M : ℝ) : ℂ)⁻¹) ^ n * cexp (-(π * I * (latticeSig B : ℂ) / 4)) * abelianSurgerySum M B

/-- `Z_M` is invariant under congruence by a unimodular integer matrix. The matrix `B`
may be degenerate. -/
theorem abelianSurgeryInvariant_congr {M : ℕ} [NeZero M] (hM : Even M) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.IsSymm) {P : Matrix (Fin n) (Fin n) ℤ}
    (hP : IsUnit P.det) :
    abelianSurgeryInvariant M (P * B * Pᵀ) = abelianSurgeryInvariant M B := by
  have hsig : latticeSig (P * B * Pᵀ) = latticeSig B := by
    have := latticeSig_congr B Pᵀ (by rwa [det_transpose])
    rwa [transpose_transpose] at this
  unfold abelianSurgeryInvariant
  rw [hsig, abelianSurgerySum_congr hM hB hP]

/-- `Z_M` does not depend on the order of the components. -/
theorem abelianSurgeryInvariant_reorder {M : ℕ} [NeZero M] (hM : Even M) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.IsSymm) (e : Equiv.Perm (Fin n)) :
    abelianSurgeryInvariant M (B.submatrix e e) = abelianSurgeryInvariant M B := by
  have hdet : IsUnit (e.permMatrix ℤ).det := by
    rw [det_permutation]; exact (Equiv.Perm.sign e).isUnit
  rw [← abelianSurgeryInvariant_congr hM hB hdet]
  congr 1
  ext a b
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, Matrix.mul_apply,
    PEquiv.toMatrix_apply, Matrix.submatrix_apply, Equiv.symm_apply_eq]

/-- `Z_M` is multiplicative over block sums of linking matrices (split links). -/
theorem abelianSurgeryInvariant_blockSum (M : ℕ) [NeZero M] {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℤ) (B : Matrix (Fin n) (Fin n) ℤ) :
    abelianSurgeryInvariant M (reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)) =
      abelianSurgeryInvariant M A * abelianSurgeryInvariant M B := by
  unfold abelianSurgeryInvariant
  rw [latticeSig_blockSum, abelianSurgerySum_blockSum, pow_add]
  have : cexp (-(π * I * ((latticeSig A + latticeSig B : ℤ) : ℂ) / 4)) =
      cexp (-(π * I * (latticeSig A : ℂ) / 4)) * cexp (-(π * I * (latticeSig B : ℂ) / 4)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [this]
  ring

/-- The unknot of framing ±1 has `Z_M = 1`: the even quadratic Gauss sum
`exp(±π i / 4) √M` cancels the signature phase and the normalization. -/
theorem abelianSurgeryInvariant_unknot {M : ℕ} [NeZero M] (hM : Even M) {sign : ℤ}
    (hsign : sign = 1 ∨ sign = -1) : abelianSurgeryInvariant M !![sign] = 1 := by
  have hpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hs : ((√M : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast hpos : (0 : ℝ) < M)).ne'
  have hg := GaussSumEven.gaussSum_even M hM hpos
  unfold abelianSurgeryInvariant
  rw [latticeSig_fin_one, abelianSurgerySum_fin_one, pow_one]
  rcases hsign with rfl | rfl
  · have : ∑ r : Fin M, cexp (π * I * (((1 : ℤ) : ℂ) * (r : ℂ) ^ 2) / M) =
        cexp (π * I / 4) * (√M : ℝ) := by
      rw [← hg]; simp
    rw [this, Int.sign_one, Int.cast_one, mul_one, Complex.exp_neg]
    have := Complex.exp_ne_zero (π * I / 4)
    field_simp
  · have : ∑ r : Fin M, cexp (π * I * (((-1 : ℤ) : ℂ) * (r : ℂ) ^ 2) / M) =
        cexp (-(π * I / 4)) * (√M : ℝ) := by
      have hc := congrArg (starRingEnd ℂ) hg
      rw [map_sum, map_mul, conj_ofReal, ← Complex.exp_conj] at hc
      have e : (starRingEnd ℂ) (π * I / 4) = -(π * I / 4) := by
        rw [show (π * I / 4 : ℂ) = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring, map_mul,
          conj_ofReal, conj_I, mul_neg]
      rw [e] at hc
      rw [← hc]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Complex.exp_conj]
      congr 1
      simp [map_div₀]
    rw [this, show Int.sign (-1) = -1 from rfl, Complex.exp_neg, Complex.exp_neg]
    have h : cexp (π * I * ((-1 : ℤ) : ℂ) / 4) = (cexp (π * I / 4))⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; push_cast; ring
    rw [h]
    have := Complex.exp_ne_zero (π * I / 4)
    field_simp

/-- `Z_M` is invariant under stabilization by ±1. -/
theorem abelianSurgeryInvariant_stabilize {M : ℕ} [NeZero M] (hM : Even M)
    (S : SurgeryPresentation) {sign : ℤ} (hsign : sign = 1 ∨ sign = -1) :
    abelianSurgeryInvariant M (stabilize S sign).linkingMatrix =
      abelianSurgeryInvariant M S.linkingMatrix := by
  rw [stabilize_linkingMatrix]
  refine (abelianSurgeryInvariant_blockSum M _ _).trans ?_
  rw [abelianSurgeryInvariant_unknot hM hsign, mul_one]

/-- `Z_M` is invariant under sliding a component over a different one. -/
theorem abelianSurgeryInvariant_handleSlide {M : ℕ} [NeZero M] (hM : Even M)
    (S : SurgeryPresentation) {i j : Fin S.numComponents} (hij : i ≠ j) :
    abelianSurgeryInvariant M (handleSlide S i j).linkingMatrix =
      abelianSurgeryInvariant M S.linkingMatrix := by
  obtain ⟨P, hP, h⟩ := handleSlide_exists_det_one_congr S hij
  refine Eq.trans ?_ (abelianSurgeryInvariant_congr hM S.symmetric (hP ▸ isUnit_one))
  exact congrArg (abelianSurgeryInvariant M (n := S.numComponents)) h

/-- **The abelian surgery invariant.** For even positive `M`, presentations related by
the surgery moves have the same value of `Z_M`. -/
theorem SurgeryEquivalent.abelianSurgeryInvariant_eq {M : ℕ} [NeZero M] (hM : Even M)
    {S T : SurgeryPresentation} (h : SurgeryEquivalent S T) :
    abelianSurgeryInvariant M S.linkingMatrix = abelianSurgeryInvariant M T.linkingMatrix := by
  induction h with
  | refl S => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | handleSlide S i j hij => exact (abelianSurgeryInvariant_handleSlide hM S hij).symm
  | stabilize S sign hsign => exact (abelianSurgeryInvariant_stabilize hM S hsign).symm

/-! ## Values -/

/-- The empty presentation of the three-sphere has `Z_M = 1`, for every positive `M`: the sum
has one term and the signature is 0. -/
theorem abelianSurgeryInvariant_surgeryS3 (M : ℕ) [NeZero M] :
    abelianSurgeryInvariant M surgeryS3.linkingMatrix = 1 := by
  have key : ∀ B : Matrix (Fin 0) (Fin 0) ℤ, abelianSurgeryInvariant M B = 1 := by
    intro B
    have hsig : latticeSig B = 0 := by
      have h := latticeSig_neg B
      rw [Subsingleton.elim (-B) B] at h
      omega
    simp [abelianSurgeryInvariant, abelianSurgerySum, abelianSurgeryPhase, hsig]
  exact key _

/-- The Gauss sum of the lens presentation at `M = 4`, by the parity of the framing. -/
theorem abelianSurgerySum_four_lens (p : ℤ) :
    abelianSurgerySum 4 (surgeryLens p).linkingMatrix =
      (if Even p then 2 else 0) + 2 * cexp (π * I * p / 4) := by
  refine (abelianSurgerySum_fin_one 4 p).trans ?_
  rw [Fin.sum_univ_four]
  have h₂ : cexp (π * I * (p * ((2 : Fin 4) : ℕ) ^ 2) / (4 : ℕ)) = if Even p then 1 else -1 := by
    have e : (π * I * (p * ((2 : Fin 4) : ℕ) ^ 2) / (4 : ℕ) : ℂ) = p * (π * I) := by
      change (π * I * (p * ((2 : ℕ) : ℂ) ^ 2) / (4 : ℕ) : ℂ) = _
      push_cast; ring
    rw [e, Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
    split_ifs with h
    · exact h.neg_one_zpow
    · exact (Int.not_even_iff_odd.mp h).neg_one_zpow
  have h₃ : cexp (π * I * (p * ((3 : Fin 4) : ℕ) ^ 2) / (4 : ℕ)) = cexp (π * I * p / 4) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨p, ?_⟩
    change (π * I * (p * ((3 : ℕ) : ℂ) ^ 2) / (4 : ℕ) : ℂ) = _
    push_cast; ring
  rw [h₂, h₃]
  split_ifs <;> simp <;> ring

/-- `|Z_4|²` of the lens presentation of framing `p`, for every integer `p`. -/
theorem normSq_abelianSurgeryInvariant_four_lens (p : ℤ) :
    normSq (abelianSurgeryInvariant 4 (surgeryLens p).linkingMatrix) =
      if Even p then 2 + 2 * Real.cos (π * p / 4) else 1 := by
  have hphase : ∀ t : ℝ, normSq (cexp (π * I * t / 4)) = 1 := by
    intro t
    rw [show (π * I * t / 4 : ℂ) = ((π * t / 4 : ℝ) : ℂ) * I by push_cast; ring,
      normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]
  have h₁ : normSq (cexp (-(π * I * (latticeSig (surgeryLens p).linkingMatrix : ℂ) / 4))) = 1 := by
    have := hphase (-(latticeSig (surgeryLens p).linkingMatrix : ℝ))
    rw [← this]; congr 2; push_cast; ring
  have h₂ : normSq (((√(4 : ℕ) : ℝ) : ℂ)⁻¹ ^ (surgeryLens p).numComponents) = 1 / 4 := by
    change normSq (((√(4 : ℕ) : ℝ) : ℂ)⁻¹ ^ 1) = 1 / 4
    rw [pow_one, map_inv₀, normSq_ofReal, Real.mul_self_sqrt (by positivity)]
    norm_num
  unfold abelianSurgeryInvariant
  rw [map_mul, map_mul, h₁, h₂, abelianSurgerySum_four_lens]
  have h₃ := hphase p
  rw [ofReal_intCast] at h₃
  split_ifs
  · have hre : (cexp (π * I * p / 4)).re = Real.cos (π * p / 4) := by
      rw [show (π * I * p / 4 : ℂ) = ((π * p / 4 : ℝ) : ℂ) * I by push_cast; ring,
        exp_ofReal_mul_I_re]
    rw [normSq_apply] at h₃ ⊢
    rw [← hre]
    simp only [add_re, add_im, mul_re, mul_im, re_ofNat, im_ofNat]
    linear_combination h₃
  · rw [zero_add, map_mul, h₃]
    norm_num [normSq_apply]

/-- The values of `|Z_4|²` for the lens presentations of framing 0 to 8. -/
theorem normSq_abelianSurgeryInvariant_four_lens_table :
    (fun p : Fin 9 => normSq (abelianSurgeryInvariant 4 (surgeryLens (p : ℕ)).linkingMatrix)) =
      ![4, 1, 2, 1, 0, 1, 2, 1, 4] := by
  have h₂ : Real.cos (π * 2 / 4) = 0 := by
    rw [show π * 2 / 4 = π / 2 by ring, Real.cos_pi_div_two]
  have h₆ : Real.cos (π * 6 / 4) = 0 := by
    rw [show π * 6 / 4 = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have h₈ : Real.cos (π * 8 / 4) = 1 := by
    rw [show π * 8 / 4 = 2 * π by ring, Real.cos_two_pi]
  funext p
  rw [normSq_abelianSurgeryInvariant_four_lens]
  fin_cases p <;> norm_num [Int.even_iff, h₂, h₆, h₈]

/-- `Z_4` vanishes on the presentation of L(4,1) by the unknot of framing 4. -/
theorem abelianSurgeryInvariant_four_lens_four :
    abelianSurgeryInvariant 4 (surgeryLens 4).linkingMatrix = 0 := by
  rw [← normSq_eq_zero]
  exact congrFun normSq_abelianSurgeryInvariant_four_lens_table 4

/-- **The U(1) invariant separates the empty presentation of the three-sphere from the
presentation of L(4,1) by the unknot of framing 4**, independently of the determinant: `Z_4`
is 1 on the first and 0 on the second. -/
theorem abelianSurgeryInvariant_four_S3_ne_lens_four :
    abelianSurgeryInvariant 4 surgeryS3.linkingMatrix ≠
      abelianSurgeryInvariant 4 (surgeryLens 4).linkingMatrix := by
  rw [abelianSurgeryInvariant_surgeryS3, abelianSurgeryInvariant_four_lens_four]
  exact one_ne_zero

/-- For odd framing `Z_4` is the phase `exp(π i (p - sign p) / 4)`. -/
theorem abelianSurgeryInvariant_four_lens_of_odd {p : ℤ} (hp : Odd p) :
    abelianSurgeryInvariant 4 (surgeryLens p).linkingMatrix =
      cexp (π * I * ((p - p.sign : ℤ) : ℂ) / 4) := by
  have hs : √((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsig : latticeSig (surgeryLens p).linkingMatrix = p.sign := latticeSig_fin_one p
  unfold abelianSurgeryInvariant
  rw [abelianSurgerySum_four_lens, hsig, ite_eq_right (Int.not_even_iff_odd.mpr hp), hs]
  change (((2 : ℝ) : ℂ)⁻¹) ^ 1 * _ * _ = _
  rw [show (π * I * ((p - p.sign : ℤ) : ℂ) / 4) =
    -(π * I * (p.sign : ℂ) / 4) + π * I * p / 4 by push_cast; ring, Complex.exp_add]
  push_cast
  ring

/-- **`Z_4` is not determined by |det|**, and neither invariant refines the other: framings 1
and 9 both give `Z_4 = 1`. The unknots of framing 3 and -3 have determinants of the same
absolute value, but `Z_4` is `i` on the first and `-i` on the second, so the surgery moves do
not relate them. -/
theorem surgeryLens_three_not_equivalent_neg_three :
    ¬ SurgeryEquivalent (surgeryLens 3) (surgeryLens (-3)) := by
  intro h
  have h' := h.abelianSurgeryInvariant_eq (M := 4) (by decide)
  rw [abelianSurgeryInvariant_four_lens_of_odd (by decide),
    abelianSurgeryInvariant_four_lens_of_odd (by decide)] at h'
  have h₁ : (π * I * ((3 - Int.sign 3 : ℤ) : ℂ) / 4) = π / 2 * I := by
    rw [show (3 - Int.sign 3 : ℤ) = 2 from rfl]; push_cast; ring
  have h₂ : (π * I * ((-3 - Int.sign (-3) : ℤ) : ℂ) / 4) = -(π / 2 * I) := by
    rw [show (-3 - Int.sign (-3) : ℤ) = -2 from rfl]; push_cast; ring
  rw [h₁, h₂, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I] at h'
  have := congrArg im h'
  norm_num at this

end SKEFTHawking
