import SKEFTHawking.QuantumNetwork.DiamondSDPDuality
import SKEFTHawking.QuantumNetwork.GeneralizedAmpDamp
import SKEFTHawking.QuantumNetwork.ComposedGateFidelity

/-!
# Exact thermal qubit distance to the identity

In input–output order, let b and c be the excitation and relaxation probabilities and
1 − a the real coherence factor. The primal and dual witnesses below meet even when
the optimal input marginal is singular. The distance uses the half-diamond convention.
-/

namespace SKEFTHawking.QuantumNetwork

open Matrix
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator

noncomputable section

/-- The endpoint branch includes equality, so division only occurs for 2a > b + c. -/
def thermalDiamondValue (a b c : ℝ) : ℝ :=
  if a ≤ max b c then max b c else (a ^ 2 - b * c) / (2 * a - b - c)

/-- Real diagonal and a symmetric coherence entry between 00 and 11. -/
def thermalBlock (u b c v w : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun i j =>
    if i = j then
      if i = (0, 0) then (u : ℂ) else if i = (0, 1) then (b : ℂ)
      else if i = (1, 0) then (c : ℂ) else (v : ℂ)
    else if (i = (0, 0) ∧ j = (1, 1)) ∨ (i = (1, 1) ∧ j = (0, 0)) then (w : ℂ)
    else 0

namespace ThermalDiamond

private theorem block_psd {k b c : ℝ} (hk : 0 ≤ k) (hb : 0 ≤ b) (hc : 0 ≤ c) (x y : ℝ) :
    (thermalBlock (k * x ^ 2) b c (k * y ^ 2) (k * x * y)).PosSemidef := by
  let s : Fin 2 × Fin 2 → ℝ := fun i => if i = (0, 0) then x else if i = (1, 1) then y else 0
  have h := ((posSemidef_smul_outer hk s).add (posSemidef_smul_outer hb s01Dep)).add
    (posSemidef_smul_outer hc s10Dep)
  convert h using 1
  ext ⟨i, j⟩ ⟨l, m⟩
  fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;>
    simp [thermalBlock, s, s01Dep, s10Dep, Prod.ext_iff] <;> ring

private theorem diag_psd {u b c v : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ b) (hc : 0 ≤ c) (hv : 0 ≤ v) :
    (thermalBlock u b c v 0).PosSemidef := by
  have e : thermalBlock u b c v 0 = Matrix.diagonal (fun i => thermalBlock u b c v 0 i i) := by
    ext i j
    by_cases h : i = j
    · subst j; simp
    · simp [thermalBlock, Matrix.diagonal_apply, h]
  rw [e]
  apply Matrix.posSemidef_diagonal_iff.mpr
  rintro ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp [thermalBlock, hu, hb, hc, hv]

private theorem slack_psd {t a : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    (thermalBlock t 0 0 t a).PosSemidef := by
  have h := (block_psd ha (le_refl 0) (le_refl 0) 1 1).add
    (diag_psd (sub_nonneg.mpr hat) (le_refl 0) (le_refl 0) (sub_nonneg.mpr hat))
  convert h using 1
  ext ⟨i, j⟩ ⟨l, m⟩
  fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;>
    simp [thermalBlock, Prod.ext_iff] <;> ring

private theorem dual_trace (t b c w : ℝ) :
    ptrace2 (thermalBlock (t - b) b c (t - c) w) = (t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ptrace2, thermalBlock, Matrix.smul_apply, Fin.sum_univ_two] <;> ring

private theorem dual_sub (t b c w a : ℝ) :
    thermalBlock (t - b) b c (t - c) w - thermalBlock (-b) b c (-c) (-a) =
      thermalBlock t 0 0 t (w + a) := by
  ext ⟨i, j⟩ ⟨l, m⟩
  fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;>
    simp [thermalBlock, Prod.ext_iff] <;> ring

private def marginal (q r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(q : ℂ), (r : ℂ)]

private theorem marginal_density {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : q + r = 1) :
    IsDensityOperator (marginal q r) := by
  constructor
  · apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    fin_cases i <;> simp [hq, hr]
  · rw [marginal, Matrix.trace_diagonal, Fin.sum_univ_two]
    change (q : ℂ) + r = 1
    exact_mod_cast hs

private theorem primal_slack {q r : ℝ} (hs : q + r = 1) :
    (marginal q r ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      thermalBlock (q*r) q r (q*r) (-(q*r))).PosSemidef := by
  have hq : q - q*r = q^2 := by linear_combination -q * hs
  have hr : r - q*r = r^2 := by linear_combination -r * hs
  have hqc : (q : ℂ) - q*r = q^2 := by exact_mod_cast hq
  have hrc : (r : ℂ) - q*r = r^2 := by exact_mod_cast hr
  have e : marginal q r ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      thermalBlock (q*r) q r (q*r) (-(q*r)) = thermalBlock (q^2) 0 0 (r^2) (q*r) := by
    ext ⟨i, j⟩ ⟨l, m⟩
    fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;>
      simp [marginal, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply,
        thermalBlock, Prod.ext_iff, hqc, hrc]
  rw [e]
  simpa using block_psd (show (0 : ℝ) ≤ 1 by norm_num) (le_refl 0) (le_refl 0) q r

private theorem primal_trace (a b c q r : ℝ) :
    (thermalBlock (-b) b c (-c) (-a) * thermalBlock (q*r) q r (q*r) (-(q*r))).trace.re =
      b*q + c*r + (2*a-b-c)*q*r := by
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    thermalBlock, Prod.ext_iff, Complex.mul_re, Complex.mul_im]
  ring

variable {m : ℕ} {K L : Fin m → Matrix (Fin 2) (Fin 2) ℂ}

private theorem upper (hK : IsKrausChannel K) (hL : IsKrausChannel L) {a b c t w : ℝ}
    (hJ : choiMatrix (krausMap K) - choiMatrix (krausMap L) = thermalBlock (-b) b c (-c) (-a))
    (ht : 0 ≤ t) (hW : (thermalBlock (t-b) b c (t-c) w).PosSemidef)
    (hw : 0 ≤ w + a) (hw' : w + a ≤ t) : diamondDist K L ≤ t := by
  have h := diamondDist_le_dual_witness hK hL hW (by rw [hJ, dual_sub]; exact slack_psd hw hw')
  rwa [dual_trace, norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_of_nonneg ht] at h

private theorem lower (hK : IsKrausChannel K) (hL : IsKrausChannel L) {a b c q r : ℝ}
    (hJ : choiMatrix (krausMap K) - choiMatrix (krausMap L) = thermalBlock (-b) b c (-c) (-a))
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : q + r = 1) :
    b*q + c*r + (2*a-b-c)*q*r ≤ diamondDist K L := by
  have hX : (thermalBlock (q*r) q r (q*r) (-(q*r))).PosSemidef := by
    simpa using block_psd (mul_nonneg hq hr) hq hr 1 (-1)
  have h := re_trace_choiDiff_mul_le_diamondDist hK hL (marginal_density hq hr hs) hX
    (primal_slack hs)
  rwa [hJ, primal_trace] at h

private theorem interior (hK : IsKrausChannel K) (hL : IsKrausChannel L) {a b c : ℝ}
    (hJ : choiMatrix (krausMap K) - choiMatrix (krausMap L) = thermalBlock (-b) b c (-c) (-a))
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hab : b < a) (hac : c < a) :
    diamondDist K L = (a^2-b*c)/(2*a-b-c) := by
  let D := 2*a-b-c
  let t := (a^2-b*c)/D
  have hD : 0 < D := by dsimp [D]; linarith
  have h₁ : t-b = (1/D)*(a-b)^2 := by
    dsimp [t]; field_simp; dsimp [D]; ring
  have h₂ : t-c = (1/D)*(a-c)^2 := by
    dsimp [t]; field_simp; dsimp [D]; ring
  have h₃ : t-a = (1/D)*(a-b)*(-(a-c)) := by
    dsimp [t]; field_simp; dsimp [D]; ring
  have ht : 0 ≤ t := by
    have hx : 0 ≤ t-b := by rw [h₁]; positivity
    linarith
  apply le_antisymm
  · have hW : (thermalBlock (t-b) b c (t-c) (t-a)).PosSemidef := by
      rw [h₁, h₂, h₃, ← neg_sq (a-c)]
      exact block_psd (by positivity) hb hc (a-b) (-(a-c))
    exact upper hK hL hJ ht hW (by linarith) (by linarith)
  · let q := (a-c)/D
    let r := (a-b)/D
    have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hac.le) hD.le
    have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hab.le) hD.le
    have hs : q + r = 1 := by
      dsimp [q,r]; rw [← add_div, div_eq_iff hD.ne']; dsimp [D]; ring
    have hv : b*q + c*r + (2*a-b-c)*q*r = t := by
      change b*q + c*r + D*q*r = t
      dsimp [t,q,r]; field_simp; dsimp [D]; ring
    exact (le_of_eq hv.symm).trans (lower hK hL hJ hq hr hs)

end ThermalDiamond

open ThermalDiamond

/-- Matching SDP certificates for a qubit Choi difference with two nonnegative
transition terms and loss of real coherence. No covariance assumption is needed. -/
theorem diamondDist_eq_thermalDiamondValue {m : ℕ} {K L : Fin m → Matrix (Fin 2) (Fin 2) ℂ}
    (hK : IsKrausChannel K) (hL : IsKrausChannel L) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hJ : choiMatrix (krausMap K) - choiMatrix (krausMap L) = thermalBlock (-b) b c (-c) (-a)) :
    diamondDist K L = thermalDiamondValue a b c := by
  unfold thermalDiamondValue
  split_ifs with h
  · apply le_antisymm
    · exact upper hK hL hJ (ha.trans h)
        (diag_psd (sub_nonneg.mpr (le_max_left b c)) hb hc (sub_nonneg.mpr (le_max_right b c)))
        (by simpa using ha) (by simpa using h)
    · rcases le_total b c with hbc | hcb
      · rw [max_eq_right hbc]
        simpa using lower hK hL hJ (le_refl 0) zero_le_one (zero_add 1)
      · rw [max_eq_left hcb]
        simpa using lower hK hL hJ zero_le_one (le_refl 0) (add_zero 1)
  · obtain ⟨hab, hac⟩ := max_lt_iff.mp (lt_of_not_ge h)
    exact interior hK hL hJ hb hc hab hac

/-! ## Generalized amplitude damping -/

private theorem scaled_entry {p : ℝ} (hp : 0 ≤ p) (x y : ℂ) :
    (Real.sqrt p : ℂ) * x * (starRingEnd ℂ) ((Real.sqrt p : ℂ) * y) =
      (p : ℂ) * (x * (starRingEnd ℂ) y) := by
  rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt hp]

theorem genAmpDamp_choi_diff {γ N : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hN0 : 0 ≤ N) (hN1 : N ≤ 1) :
    choiMatrix (krausMap (genAmpDampKraus γ N)) - choiMatrix (krausMap (idKrausPad 3 2)) =
      thermalBlock (-(N*γ)) (N*γ) ((1-N)*γ) (-((1-N)*γ)) (-(1-Real.sqrt (1-γ))) := by
  ext ⟨i, j⟩ ⟨l, m⟩
  rw [Matrix.sub_apply, choiMatrix_krausMap_apply]
  simp only [choiMatrix, krausMap_idKrausPad, Fin.sum_univ_four, genAmpDampKraus,
    Matrix.smul_apply, smul_eq_mul, scaled_entry hN0, scaled_entry (sub_nonneg.mpr hN1)]
  fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;>
    simp [thermalBlock, Matrix.single_apply, Prod.ext_iff, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr hγ1), Real.mul_self_sqrt hγ0] <;>
    push_cast <;> ring

/-- Exact generalized amplitude-damping distance, including both bath endpoints. -/
theorem diamondDist_genAmpDamp_eq {γ N : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hN0 : 0 ≤ N) (hN1 : N ≤ 1) :
    diamondDist (genAmpDampKraus γ N) (idKrausPad 3 2) =
      thermalDiamondValue (1 - Real.sqrt (1-γ)) (N*γ) ((1-N)*γ) :=
  diamondDist_eq_thermalDiamondValue (isKrausChannel_genAmpDampKraus hγ0 hγ1 hN0 hN1)
    (isKrausChannel_idKrausPad 3 2) (one_sub_sqrt_nonneg hγ0)
    (mul_nonneg hN0 hγ0) (mul_nonneg (sub_nonneg.mpr hN1) hγ0)
    (genAmpDamp_choi_diff hγ0 hγ1 hN0 hN1)

/-- At zero bath population the two Kraus representations give the same distance. -/
theorem diamondDist_genAmpDamp_zero_eq_ampDamp {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    diamondDist (genAmpDampKraus γ 0) (idKrausPad 3 2) =
      diamondDist (ampDampKraus γ) (idKrausPad 1 2) := by
  have hs := Real.sq_sqrt (sub_nonneg.mpr hγ1)
  have h : 1 - Real.sqrt (1-γ) ≤ γ := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg (1-γ)) (one_sub_sqrt_nonneg hγ0)]
  rw [diamondDist_genAmpDamp_eq hγ0 hγ1 le_rfl zero_le_one, diamondDist_ampDamp_eq hγ0 hγ1]
  simp [thermalDiamondValue, max_eq_right hγ0, h]

/-! ## Dephasing followed by damping -/

private theorem dephase_single {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i l : Fin 2) :
    krausMap (dephasingKraus p) (Matrix.single i l 1) =
      (if i = l then 1 else 1 - 2*(p : ℂ)) • (Matrix.single i l 1) := by
  ext j m
  have h := congrArg (fun A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ => A (i,j) (l,m)) (dephasing_choi_diff hp0 hp1)
  simp only [Matrix.sub_apply, Matrix.smul_apply, choiMatrix, krausMap_idKrausPad,
    smul_eq_mul] at h
  rw [sub_eq_iff_eq_add.mp h]
  fin_cases i <;> fin_cases l <;> fin_cases j <;> fin_cases m <;>
    simp [dephasingChoiBase, Matrix.smul_apply, Matrix.single_apply, Prod.ext_iff] <;> ring

theorem coherenceKraus_choi_diff {γ p : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    choiMatrix (krausMap (coherenceKraus γ p)) -
      choiMatrix (krausMap (composeKraus (idKrausPad 1 2) (idKrausPad 1 2))) =
      thermalBlock (-0) 0 γ (-γ) (-(1-Real.sqrt (1-γ)*(1-2*p))) := by
  ext ⟨i, j⟩ ⟨l, m⟩
  have h := congrArg (fun A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ => A (i,j) (l,m)) (ampDamp_choi_diff hγ0 hγ1)
  simp only [Matrix.sub_apply, choiMatrix, krausMap_idKrausPad] at h
  simp only [Matrix.sub_apply, choiMatrix, coherenceKraus, krausMap_composeKraus,
    krausMap_idKrausPad, dephase_single hp0 hp1, krausMap_smul, Matrix.smul_apply,
    smul_eq_mul, sub_eq_iff_eq_add.mp h]
  fin_cases i <;> fin_cases l <;> fin_cases j <;> fin_cases m <;>
    simp [ampDampChoiDiff, thermalBlock, Matrix.single_apply, Prod.ext_iff] <;> ring

/-- Exact distance to the composed identity for all dephasing probabilities. -/
theorem diamondDist_coherenceKraus_eq {γ p : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    diamondDist (coherenceKraus γ p) (composeKraus (idKrausPad 1 2) (idKrausPad 1 2)) =
      thermalDiamondValue (1 - Real.sqrt (1-γ)*(1-2*p)) 0 γ := by
  have ha : 0 ≤ 1 - Real.sqrt (1-γ)*(1-2*p) := by
    nlinarith [one_sub_sqrt_nonneg hγ0, mul_nonneg (Real.sqrt_nonneg (1-γ)) hp0]
  exact diamondDist_eq_thermalDiamondValue (isKrausChannel_coherenceKraus hγ0 hγ1 hp0 hp1)
    (isKrausChannel_composeKraus (isKrausChannel_idKrausPad 1 2) (isKrausChannel_idKrausPad 1 2))
    ha le_rfl hγ0 (coherenceKraus_choi_diff hγ0 hγ1 hp0 hp1)

/-- Distance to the identity in the model with pure dephasing time T2. -/
def coherenceDiamondValue (t T1 T2 : ℝ) : ℝ :=
  thermalDiamondValue (1 - Real.sqrt (1 - cohGamma t T1) * (1 - 2 * cohP t T2)) 0 (cohGamma t T1)

theorem diamondDist_coherenceChannel_eq {t T1 T2 : ℝ} (ht : 0 ≤ t) (hT1 : 0 < T1) (hT2 : 0 < T2) :
    diamondDist (coherenceChannel t T1 T2) (composeKraus (idKrausPad 1 2) (idKrausPad 1 2)) =
      coherenceDiamondValue t T1 T2 :=
  diamondDist_coherenceKraus_eq (cohGamma_nonneg ht hT1) cohGamma_le_one
    (cohP_nonneg ht hT2) cohP_le_one

variable {c : ℕ} {ctrl ctrlId : Fin c → Matrix (Fin 2) (Fin 2) ℂ}

/-- Only the coherence summand is exact. Composition still gives an upper bound. -/
theorem diamondDist_coherence_after_control_le_exact {t T1 T2 ε : ℝ}
    (ht : 0 ≤ t) (hT1 : 0 < T1) (hT2 : 0 < T2)
    (hctrl : IsKrausChannel ctrl) (hctrlId : IsKrausChannel ctrlId)
    (hε : diamondDist ctrl ctrlId ≤ ε) :
    diamondDist (composeKraus (coherenceChannel t T1 T2) ctrl)
        (composeKraus (composeKraus (idKrausPad 1 2) (idKrausPad 1 2)) ctrlId)
      ≤ coherenceDiamondValue t T1 T2 + ε := by
  have hcomp := diamondDist_composeKraus_le
    (isKrausChannel_coherenceChannel ht hT1 hT2)
    (isKrausChannel_composeKraus (isKrausChannel_idKrausPad 1 2) (isKrausChannel_idKrausPad 1 2))
    hctrl hctrlId
  exact hcomp.trans (add_le_add (diamondDist_coherenceChannel_eq ht hT1 hT2).le hε)

/-- Stabilized square-root fidelity budget using the exact coherence contribution. -/
theorem sqrtFidelity_coherence_after_control_ge_exact {t T1 T2 ε : ℝ}
    (ht : 0 ≤ t) (hT1 : 0 < T1) (hT2 : 0 < T2)
    (hctrl : IsKrausChannel ctrl) (hctrlId : IsKrausChannel ctrlId)
    (hε : diamondDist ctrl ctrlId ≤ ε)
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hρ : IsDensityOperator ρ) :
    1 - (coherenceDiamondValue t T1 T2 + ε)
      ≤ sqrtFidelity
          (krausMap_isDensityOperator (isKrausChannel_tensorKraus
            (isKrausChannel_composeKraus (isKrausChannel_coherenceChannel ht hT1 hT2) hctrl)) hρ).1
          (krausMap_isDensityOperator (isKrausChannel_tensorKraus
            (isKrausChannel_composeKraus (isKrausChannel_composeKraus
              (isKrausChannel_idKrausPad 1 2) (isKrausChannel_idKrausPad 1 2)) hctrlId)) hρ).1 := by
  have hbr := sqrtFidelity_output_ge_one_sub_diamondDist
    (isKrausChannel_composeKraus (isKrausChannel_coherenceChannel ht hT1 hT2) hctrl)
    (isKrausChannel_composeKraus (isKrausChannel_composeKraus
      (isKrausChannel_idKrausPad 1 2) (isKrausChannel_idKrausPad 1 2)) hctrlId) hρ
  have hb := diamondDist_coherence_after_control_le_exact ht hT1 hT2 hctrl hctrlId hε
  linarith

end

end SKEFTHawking.QuantumNetwork
