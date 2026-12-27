import Mathlib
import SKEFTHawking.RibbonCategory
import SKEFTHawking.SU2kMTC
import SKEFTHawking.FibonacciMTC
import SKEFTHawking.SU2kSMatrixSine

/-!
# Self-dual modular data with twists

`SelfDualModularData` extends the library's `ModularTensorData ℂ` by twists, a central charge and
the relations `Sᵀ = S`, `S Sᵀ = 1`, Verlinde and `(S T)³ = exp(2πi c/8) S²`. These are necessary
conditions on the modular data of a modular category whose objects are all self-dual. They are not
sufficient: finite order of the twists and the Frobenius–Schur indicator condition are not imposed,
and the Ising `S` admits a term for every rational `c` (`isingAny`). This is finite numerical data,
not a category: it carries no F- or R-symbols.

Terms: SU(2)_k for every `k`; the library matrices at `k = 1, …, 5`; Ising; Fibonacci.
SU(2)_2 and Ising have the same `S`, `d`, `N` and differ in the twist and central charge.
-/

open Finset SKEFTHawking.SU2kSine SKEFTHawking.SU2kConcrete
open scoped Real

namespace SKEFTHawking

/-- Numerical `S`, `T`, fusion data over `ℂ` satisfying the self-dual modular relations. Not a
realizability statement; see the module header. -/
structure SelfDualModularData extends ModularTensorData ℂ where
  /-- `Sᵀ = S`. It follows from `S_orth` and `modular_rel` (`transpose_eq_of_rel`); kept as a field
  for convenience. -/
  S_symm : toPreModularData.symmetric
  /-- `S Sᵀ = 1`. -/
  S_orth : toPreModularData.unitary
  /-- Sign normalization of `S`; `-S` would shift the central charge by 4. -/
  S_vacuum_pos : 0 < (S ⟨0, hn⟩ ⟨0, hn⟩).re
  /-- No vacuum-row entry vanishes, so the Verlinde quotient is a true quotient. -/
  S_vacuum_ne : ∀ l, S ⟨0, hn⟩ l ≠ 0
  /-- Verlinde: `N_ij^m = ∑_l S_il S_jl S_ml / S_0l`. -/
  verlinde_eq : toPreModularData.verlinde
  /-- `d_i = S_0i / S_00`. -/
  d_eq : ∀ i, d i = S ⟨0, hn⟩ i / S ⟨0, hn⟩ ⟨0, hn⟩
  /-- Twists, the diagonal of `T`. -/
  θ : Fin n → ℂ
  θ_vacuum : θ ⟨0, hn⟩ = 1
  θ_unit : ∀ i, ‖θ i‖ = 1
  /-- Central charge (determined modulo 8 by the other fields). -/
  c : ℚ
  /-- `(S T)³ = exp(2πi c/8) S²`. -/
  modular_rel : (S * Matrix.diagonal θ) ^ 3 =
    Complex.exp (2 * π * Complex.I * (c : ℂ) / 8) • S ^ 2

namespace SelfDualModularData

/-- The entrywise relation `T S T S T = ζ S` gives `(S T)³ = ζ S²`. -/
theorem rel_of_entries {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ) (θ : Fin n → ℂ) (ζ : ℂ)
    (h : ∀ i j, θ i * (∑ l, S i l * θ l * S l j) * θ j = ζ * S i j) :
    (S * Matrix.diagonal θ) ^ 3 = ζ • S ^ 2 := by
  have h1 : Matrix.diagonal θ * (S * Matrix.diagonal θ * S) * Matrix.diagonal θ = ζ • S := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      ← h i j]
    simp only [Matrix.mul_diagonal]
  calc (S * Matrix.diagonal θ) ^ 3
      = S * (Matrix.diagonal θ * (S * Matrix.diagonal θ * S) * Matrix.diagonal θ) := by
        simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
    _ = ζ • S ^ 2 := by rw [h1, Matrix.mul_smul, pow_two]

variable (D : SelfDualModularData)

/-- The vacuum. -/
def vac : Fin D.n := ⟨0, D.hn⟩

theorem symm_apply (i j : Fin D.n) : D.S i j = D.S j i := by
  have := congrFun (congrFun D.S_symm j) i
  simpa [Matrix.transpose_apply] using this

theorem row_orth (i j : Fin D.n) : ∑ l, D.S i l * D.S j l = if i = j then 1 else 0 := by
  have := congrFun (congrFun D.S_orth i) j
  simpa [Matrix.mul_apply, Matrix.one_apply] using this

theorem S_sq : D.S * D.S = 1 := by
  have := D.S_orth
  rwa [PreModularData.unitary, D.S_symm] at this

/-- The unit law of the fusion rules is a consequence. -/
theorem fusion_unit (j m : Fin D.n) : D.N D.vac j m = if j = m then 1 else 0 := by
  have h := D.verlinde_eq D.vac j m
  have : ∑ l, D.S D.vac l * D.S j l * D.S m l / D.S ⟨0, D.hn⟩ l = if j = m then 1 else 0 := by
    rw [← D.row_orth j m]
    refine sum_congr rfl fun l _ => ?_
    have := D.S_vacuum_ne l
    change D.S ⟨0, D.hn⟩ l * _ * _ / _ = _
    field_simp
  rw [this] at h
  exact_mod_cast h

theorem character (i j l : Fin D.n) :
    ∑ m, (D.N i j m : ℂ) * D.S m l = D.S i l * D.S j l / D.S D.vac l := by
  have h : ∀ m, (D.N i j m : ℂ) * D.S m l =
      ∑ p, D.S i p * D.S j p / D.S D.vac p * (D.S p m * D.S l m) := by
    intro m
    rw [D.verlinde_eq i j m, sum_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [D.symm_apply p m, D.symm_apply l m]
    change _ / D.S D.vac p * _ = _
    ring
  simp_rw [h]
  rw [sum_comm]
  simp_rw [← mul_sum, D.row_orth]
  simp

/-- Quantum dimensions multiply according to the fusion rules. -/
theorem dimConsistent : D.toPreModularData.dimConsistent := by
  intro i j
  have h0 := D.S_vacuum_ne D.vac
  have h := D.character i j D.vac
  have hd : ∀ m, D.d m = D.S m D.vac / D.S D.vac D.vac := by
    intro m; rw [D.d_eq m, D.symm_apply m]; rfl
  simp_rw [hd]
  rw [show ∑ m, (D.N i j m : ℂ) * (D.S m D.vac / D.S D.vac D.vac) =
    (∑ m, (D.N i j m : ℂ) * D.S m D.vac) / D.S D.vac D.vac by
      rw [sum_div]; exact sum_congr rfl fun m _ => by ring, h]
  change D.S D.vac D.vac ≠ 0 at h0
  field_simp

theorem fusion_swap (i j m : Fin D.n) : D.N i j m = D.N i m j := by
  have h1 := D.verlinde_eq i j m
  have h2 := D.verlinde_eq i m j
  have : (D.N i j m : ℂ) = D.N i m j := by
    rw [h1, h2]; exact sum_congr rfl fun l _ => by ring
  exact_mod_cast this

/-- `S` is real: its normalized columns are eigenvalues of the symmetric fusion matrices. -/
theorem S_real (i l : Fin D.n) : (starRingEnd ℂ) (D.S i l) = D.S i l := by
  set z := D.S D.vac l with hz
  have hz0 : z ≠ 0 := D.S_vacuum_ne l
  -- the ratios are real
  have ratio : ∀ i, (starRingEnd ℂ) (D.S i l / z) = D.S i l / z := by
    intro i
    have ev : ∀ j, ∑ m, (D.N i j m : ℂ) * D.S m l = D.S i l / z * D.S j l := by
      intro j; rw [D.character]; ring
    set nn : ℂ := ∑ j, (starRingEnd ℂ) (D.S j l) * D.S j l with hnn
    have hnn0 : nn ≠ 0 := by
      have : nn = ((∑ j, Complex.normSq (D.S j l) : ℝ) : ℂ) := by
        rw [hnn, Complex.ofReal_sum]
        exact sum_congr rfl fun j _ => by rw [mul_comm, Complex.mul_conj]
      rw [this]
      have hp : 0 < ∑ j, Complex.normSq (D.S j l) :=
        sum_pos' (fun j _ => Complex.normSq_nonneg _)
          ⟨D.vac, mem_univ _, Complex.normSq_pos.mpr hz0⟩
      exact_mod_cast hp.ne'
    have q1 : ∑ j, ∑ m, (starRingEnd ℂ) (D.S j l) * ((D.N i j m : ℂ) * D.S m l) =
        D.S i l / z * nn := by
      rw [hnn, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [← mul_sum, ev j]; ring
    have q2 : (starRingEnd ℂ) (∑ j, ∑ m, (starRingEnd ℂ) (D.S j l) * ((D.N i j m : ℂ) * D.S m l)) =
        ∑ j, ∑ m, (starRingEnd ℂ) (D.S j l) * ((D.N i j m : ℂ) * D.S m l) := by
      simp only [map_sum, map_mul, Complex.conj_conj, Complex.conj_natCast]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun m _ => ?_
      rw [D.fusion_swap i m j]; ring
    have q3 : (starRingEnd ℂ) nn = nn := by
      rw [hnn, map_sum]
      exact sum_congr rfl fun j _ => by rw [map_mul, Complex.conj_conj]; ring
    rw [q1, map_mul, q3] at q2
    exact mul_right_cancel₀ hnn0 q2
  -- the vacuum entry is real
  have hzr : (starRingEnd ℂ) z = z := by
    have re : ∀ i, D.S i l / z = (((D.S i l / z).re : ℝ) : ℂ) := fun i =>
      (Complex.conj_eq_iff_re.mp (ratio i)).symm
    set R : ℝ := ∑ i, (D.S i l / z).re ^ 2 with hR
    have hR0 : 0 ≤ R := sum_nonneg fun i _ => sq_nonneg _
    have e : z ^ 2 * (R : ℂ) = 1 := by
      have h := D.row_orth l l
      simp only [ite_true] at h
      rw [← h, hR, Complex.ofReal_sum, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Complex.ofReal_pow, ← re i, D.symm_apply l i]
      field_simp
    have im := congrArg Complex.im e
    have rr := congrArg Complex.re e
    simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im, mul_zero, sub_zero, zero_add] at im rr
    have hRne : R ≠ 0 := by rintro h; rw [h] at rr; simp at rr
    have hxy : z.re * z.im = 0 := by
      rcases mul_eq_zero.mp im with h | h
      · linarith
      · exact absurd h hRne
    rw [Complex.conj_eq_iff_im]
    rcases mul_eq_zero.mp hxy with h | h
    · rw [h] at rr
      nlinarith [mul_nonneg (mul_self_nonneg z.im) hR0]
    · exact h
  have h1 := ratio i
  rw [map_div₀, hzr] at h1
  rwa [div_left_inj₀ hz0] at h1

/-- Hence `S` is unitary in the usual sense. -/
theorem S_unitary : D.S * D.S.conjTranspose = 1 := by
  have : D.S.conjTranspose = D.S.transpose := by
    ext i j; exact D.S_real j i
  rw [this]; exact D.S_orth

/-- Gauss-sum form: `S_00 ∑ d_l² θ_l = exp(2πi c/8)`, so `c` is fixed modulo 8. -/
theorem gauss_sum :
    D.S D.vac D.vac * ∑ l, D.d l ^ 2 * D.θ l = Complex.exp (2 * π * Complex.I * (D.c : ℂ) / 8) := by
  set ζ := Complex.exp (2 * π * Complex.I * (D.c : ℂ) / 8) with hζ
  have h0 : D.S D.vac D.vac ≠ 0 := D.S_vacuum_ne D.vac
  have h := congrArg (fun M => D.S * M) D.modular_rel
  have h1 : D.S * (D.S * Matrix.diagonal D.θ) ^ 3 =
      Matrix.diagonal D.θ * (D.S * Matrix.diagonal D.θ * D.S) * Matrix.diagonal D.θ := by
    calc D.S * (D.S * Matrix.diagonal D.θ) ^ 3
        = (D.S * D.S) * (Matrix.diagonal D.θ * (D.S * Matrix.diagonal D.θ * D.S) *
            Matrix.diagonal D.θ) := by
          simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
      _ = _ := by rw [D.S_sq, one_mul]
  have h2 : D.S * (ζ • D.S ^ 2) = ζ • D.S := by
    rw [Matrix.mul_smul, pow_two, D.S_sq, mul_one]
  simp only [h1, ← hζ, h2] at h
  have h3 := congrFun (congrFun h D.vac) D.vac
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
    show D.θ D.vac = 1 from D.θ_vacuum, one_mul, mul_one] at h3
  simp only [Matrix.mul_diagonal] at h3
  refine mul_right_cancel₀ h0 ?_
  rw [← h3, mul_sum, sum_mul]
  refine sum_congr rfl fun l _ => ?_
  rw [D.d_eq l, D.symm_apply l D.vac]
  change D.S D.vac D.vac * ((D.S D.vac l / D.S D.vac D.vac) ^ 2 * _) * _ = _
  field_simp

end SelfDualModularData

open SelfDualModularData

/-! ## Builder from a real S-matrix -/

/-- Embedding of a real matrix in `ℂ`. -/
noncomputable def SelfDualModularData.toC {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  S.map (fun x : ℝ => (x : ℂ))

/-- Modular data from a real symmetric orthogonal matrix. -/
noncomputable def SelfDualModularData.ofReal (n : ℕ) (hn : n > 0)
    (S : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (N : Fin n → Fin n → Fin n → ℕ)
    (θ : Fin n → ℂ) (c : ℚ)
    (symm : S.transpose = S) (orth : S * S.transpose = 1)
    (pos : 0 < S ⟨0, hn⟩ ⟨0, hn⟩) (ne : ∀ l, S ⟨0, hn⟩ l ≠ 0)
    (ver : ∀ i j m, ∑ l, S i l * S j l * S m l / S ⟨0, hn⟩ l = (N i j m : ℝ))
    (dim : ∀ i, d i = S ⟨0, hn⟩ i / S ⟨0, hn⟩ ⟨0, hn⟩)
    (θ0 : θ ⟨0, hn⟩ = 1) (θu : ∀ i, ‖θ i‖ = 1)
    (rel : ∀ i j, θ i * (∑ l, (S i l : ℂ) * θ l * (S l j : ℂ)) * θ j =
      Complex.exp (2 * π * Complex.I * (c : ℂ) / 8) * (S i j : ℂ)) :
    SelfDualModularData :=
  have orthC : toC S * (toC S).transpose = 1 := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M.map Complex.ofRealHom) orth
    simp only [Matrix.map_mul, Matrix.map_one, map_zero, map_one] at h
    exact h
  { n := n
    hn := hn
    S := toC S
    d := fun i => (d i : ℂ)
    N := N
    is_modular := by
      intro h
      have h2 := congrArg Matrix.det orthC
      change (toC S).det = 0 at h
      rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at h2
      exact zero_ne_one h2
    S_symm := by
      change (toC S).transpose = toC S
      ext i j
      exact congrArg Complex.ofReal (congrFun (congrFun symm i) j)
    S_orth := orthC
    S_vacuum_pos := by change 0 < ((S ⟨0, hn⟩ ⟨0, hn⟩ : ℝ) : ℂ).re; simpa using pos
    S_vacuum_ne := fun l => by
      change ((S ⟨0, hn⟩ l : ℝ) : ℂ) ≠ 0; exact_mod_cast ne l
    verlinde_eq := fun i j m => by
      have := congrArg Complex.ofReal (ver i j m)
      push_cast at this
      exact this.symm
    d_eq := fun i => by
      have := congrArg Complex.ofReal (dim i)
      push_cast at this
      exact this
    θ := θ
    θ_vacuum := θ0
    θ_unit := θu
    c := c
    modular_rel := SelfDualModularData.rel_of_entries (toC S) θ _ rel }

/-! ## SU(2)_k -/

theorem su2kTheta_zero (k : ℕ) : su2kTheta k 0 = 1 := by simp [su2kTheta]

theorem su2kTheta_norm (k : ℕ) (j : Fin (k + 1)) : ‖su2kTheta k j‖ = 1 := by
  rw [su2kTheta, show 2 * (π : ℂ) * Complex.I *
      (((j : ℕ) : ℂ) * (((j : ℕ) : ℂ) + 2) / (4 * ((k : ℂ) + 2))) =
    ((2 * π * ((j : ℕ) * ((j : ℕ) + 2) / (4 * (k + 2))) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- SU(2)_k data built on any matrix `S` equal to the sine matrix. -/
noncomputable def su2kOf (k : ℕ) (S : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (hS : S = sineS k)
    (d : Fin (k + 1) → ℝ) (hd : ∀ i, d i = S 0 i / S 0 0) : SelfDualModularData :=
  SelfDualModularData.ofReal (k + 1) k.succ_pos S d (su2kFusion k) (su2kTheta k) (3 * k / (k + 2))
    (by rw [hS]; exact sineS_transpose k)
    (by rw [hS]; exact sineS_mul_transpose k)
    (by rw [hS]; exact sineS_vacuum_pos k 0)
    (by rw [hS]; exact fun l => (sineS_vacuum_pos k l).ne')
    (by rw [hS]; exact sineS_verlinde k)
    hd (su2kTheta_zero k) (su2kTheta_norm k)
    (by rw [hS]; intro i j; push_cast; exact sineS_modular k i j)

/-- **SU(2)_k modular data for every level `k`**, with `c = 3k/(k+2)`. -/
noncomputable def su2kModular (k : ℕ) : SelfDualModularData :=
  su2kOf k (sineS k) rfl (fun i => sineS k 0 i / sineS k 0 0) (fun _ => rfl)

/-- SU(2)_1 (semion), on `S_k1`; `c = 1`. -/
noncomputable def su2k1Modular : SelfDualModularData :=
  su2kOf 1 S_k1 S_k1_eq_sine ![1, 1] (by intro i; fin_cases i <;> simp [S_k1])

theorem su2k2Modular_dim (i : Fin 3) : (![1, √2, 1] : Fin 3 → ℝ) i = S_k2 0 i / S_k2 0 0 := by
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  have h2' : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases i
  · simp [S_k2]
  · change √2 = 1 / √2 / (1 / 2); field_simp; linarith
  · simp [S_k2]

/-- SU(2)_2, on `S_k2`; `c = 3/2`. Not the Ising theory: see `isingModular`. -/
noncomputable def su2k2Modular : SelfDualModularData :=
  su2kOf 2 S_k2 S_k2_eq_sine ![1, √2, 1] su2k2Modular_dim

/-- SU(2)_3, on `S_k3`; `c = 9/5`. -/
noncomputable def su2k3Modular : SelfDualModularData :=
  su2kOf 3 S_k3 S_k3_eq_sine ![1, Real.goldenRatio, Real.goldenRatio, 1] (by
    have h := lam_k3_pos.ne'
    intro i; fin_cases i <;> simp [S_k3, M_k3, h])

/-- SU(2)_4, on `S_k4`; `c = 2`. -/
noncomputable def su2k4Modular : SelfDualModularData :=
  su2kOf 4 S_k4 S_k4_eq_sine ![1, √3, 2, √3, 1] (by
    have h := lam_k4_pos.ne'
    intro i; fin_cases i <;> simp [S_k4, M_k4, h])

/-- SU(2)_5, on `S_k5`; `c = 15/7`. -/
noncomputable def su2k5Modular : SelfDualModularData :=
  su2kOf 5 S_k5 S_k5_eq_sine ![1, c7, c7 ^ 2 - 1, c7 ^ 2 - 1, c7, 1] (by
    have h := lam_k5_pos.ne'
    intro i; fin_cases i <;> simp [S_k5, M_k5, h])

theorem su2k_central_charges :
    su2k1Modular.c = 1 ∧ su2k2Modular.c = 3 / 2 ∧ su2k3Modular.c = 9 / 5 ∧
      su2k4Modular.c = 2 ∧ su2k5Modular.c = 15 / 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [su2k1Modular, su2k2Modular, su2k3Modular, su2k4Modular, su2k5Modular, su2kOf,
      SelfDualModularData.ofReal]

/-! ## Ising -/

/-- `w = exp(πi/8)`, the Ising twist of `σ`. -/
noncomputable def SelfDualModularData.isingW : ℂ := Complex.exp (π * Complex.I / 8)

theorem SelfDualModularData.isingW_pow8 : isingW ^ 8 = -1 := by
  rw [isingW, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]; congr 1; push_cast; ring

theorem SelfDualModularData.inv_sqrt2_w : (((1 / √2 : ℝ)) : ℂ) = (isingW ^ 2 - isingW ^ 6) / 2 := by
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  have h2' : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have e1 : (1 / √2 : ℝ) = Real.cos (π / 4) := by
    rw [Real.cos_pi_div_four]; field_simp; linarith
  have e2 : isingW ^ 2 = Complex.exp ((π / 4 : ℂ) * Complex.I) := by
    rw [isingW, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have e3 : -isingW ^ 6 = Complex.exp (-(π / 4 : ℂ) * Complex.I) := by
    have : isingW ^ 6 * -1 = isingW ^ 6 * Complex.exp (-(π * Complex.I)) := by
      rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    rw [← mul_neg_one, this, isingW, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [e1, Complex.ofReal_cos, Complex.cos]
  push_cast
  rw [← e2, ← e3]; ring

/-- Ising twists `(1, exp(πi/8), -1)`. -/
noncomputable def isingTheta : Fin 3 → ℂ := ![1, isingW, -1]

theorem ising_rel (i j : Fin 3) :
    isingTheta i * (∑ l, (S_k2 i l : ℂ) * isingTheta l * (S_k2 l j : ℂ)) * isingTheta j =
      isingW * (S_k2 i j : ℂ) := by
  have h := isingW_pow8
  have s00 : ((S_k2 0 0 : ℝ) : ℂ) = 1 / 2 := by simp [S_k2]
  have s01 : ((S_k2 0 1 : ℝ) : ℂ) = (isingW ^ 2 - isingW ^ 6) / 2 := inv_sqrt2_w
  have s02 : ((S_k2 0 2 : ℝ) : ℂ) = 1 / 2 := by simp [S_k2]
  have s10 : ((S_k2 1 0 : ℝ) : ℂ) = (isingW ^ 2 - isingW ^ 6) / 2 := inv_sqrt2_w
  have s11 : ((S_k2 1 1 : ℝ) : ℂ) = 0 := by simp [S_k2]
  have s12 : ((S_k2 1 2 : ℝ) : ℂ) = -((isingW ^ 2 - isingW ^ 6) / 2) := by
    rw [← inv_sqrt2_w, ← Complex.ofReal_neg]; rfl
  have s20 : ((S_k2 2 0 : ℝ) : ℂ) = 1 / 2 := by simp [S_k2]
  have s21 : ((S_k2 2 1 : ℝ) : ℂ) = -((isingW ^ 2 - isingW ^ 6) / 2) := by
    rw [← inv_sqrt2_w, ← Complex.ofReal_neg]; rfl
  have s22 : ((S_k2 2 2 : ℝ) : ℂ) = 1 / 2 := by simp [S_k2]
  have t0 : isingTheta 0 = 1 := rfl
  have t1 : isingTheta 1 = isingW := rfl
  have t2 : isingTheta 2 = -1 := rfl
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_three, s00, s01, s02, s10, s11, s12, s20, s21, s22, t0, t1, t2]
  · linear_combination (-(1 / 2) * isingW + 1 / 4 * isingW ^ 5) * h
  · ring
  · linear_combination (-(1 / 2) * isingW + 1 / 4 * isingW ^ 5) * h
  · ring
  · ring
  · ring
  · linear_combination (-(1 / 2) * isingW + 1 / 4 * isingW ^ 5) * h
  · ring
  · linear_combination (-(1 / 2) * isingW + 1 / 4 * isingW ^ 5) * h

/-- **Ising modular data**: `θ_σ = exp(πi/8)`, `c = 1/2`. -/
noncomputable def isingModular : SelfDualModularData :=
  SelfDualModularData.ofReal 3 (by norm_num) S_k2 ![1, √2, 1] (su2kFusion 2) isingTheta (1 / 2)
    S_k2_symmetric S_k2_unitary (by simp [S_k2])
    (by rw [S_k2_eq_sine]; exact fun l => (sineS_vacuum_pos 2 l).ne')
    verlinde_k2_full su2k2Modular_dim rfl
    (by
      intro i
      have hw : ‖isingW‖ = 1 := by
        rw [isingW, show (π : ℂ) * Complex.I / 8 = ((π / 8 : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      fin_cases i
      · simp [isingTheta]
      · simpa [isingTheta] using hw
      · simp [isingTheta])
    (by
      intro i j
      rw [ising_rel i j, isingW]
      congr 2; push_cast; ring)

/-- SU(2)_2 and Ising share `S`, `d`, `N` but have different `σ` twist and central charge. -/
theorem ising_vs_su2k2 :
    isingModular.toModularTensorData = su2k2Modular.toModularTensorData ∧
    isingModular.c = 1 / 2 ∧ su2k2Modular.c = 3 / 2 ∧
    isingTheta 1 = Complex.exp (π * Complex.I / 8) ∧
    su2kTheta 2 1 = Complex.exp (3 * π * Complex.I / 8) ∧
    isingTheta 1 ≠ su2kTheta 2 1 := by
  have e : su2kTheta 2 1 = Complex.exp (3 * π * Complex.I / 8) := by
    rw [su2kTheta]; congr 1; push_cast [Fin.val_one]; ring
  refine ⟨rfl, rfl, su2k_central_charges.2.1, rfl, e, ?_⟩
  rw [e]
  intro h
  change Complex.exp _ = _ at h
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have hpi : (π : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  have : (π * Complex.I) * (1 : ℂ) = (π * Complex.I) * (3 + 16 * n) := by
    linear_combination 8 * hn
  have h2 : (1 : ℤ) = 3 + 16 * n := by exact_mod_cast mul_left_cancel₀ hpi this
  omega

/-- The mixed datum "Ising twists with the SU(2)_2 central charge 3/2" violates the
modular relation. -/
theorem ising_rejects_c_three_halves :
    ¬ (toC S_k2 * Matrix.diagonal isingTheta) ^ 3 =
      Complex.exp (2 * π * Complex.I * ((3 / 2 : ℚ) : ℂ) / 8) • toC S_k2 ^ 2 := by
  intro h
  have h1 : (toC S_k2 * Matrix.diagonal isingTheta) ^ 3 = isingW • toC S_k2 ^ 2 :=
    SelfDualModularData.rel_of_entries _ _ _ ising_rel
  have h2 : toC S_k2 ^ 2 = 1 := by rw [pow_two]; exact isingModular.S_sq
  rw [h1, h2] at h
  have h3 := congrFun (congrFun h 0) 0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h3
  rw [isingW, Complex.exp_eq_exp_iff_exists_int] at h3
  obtain ⟨n, hn⟩ := h3
  have hpi : (π : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  have : (π * Complex.I) * (1 : ℂ) = (π * Complex.I) * (3 + 16 * n) := by
    push_cast at hn; linear_combination 8 * hn
  have h2 : (1 : ℤ) = 3 + 16 * n := by exact_mod_cast mul_left_cancel₀ hpi this
  omega

/-! ## Fibonacci -/

open FibonacciMTC

/-- `v = exp(πi/10)`. -/
noncomputable def SelfDualModularData.fibV : ℂ := Complex.exp (π * Complex.I / 10)

theorem SelfDualModularData.fibV_pow10 : fibV ^ 10 = -1 := by
  rw [fibV, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]; congr 1; push_cast; ring

theorem two_cos_eq (t : ℝ) (m : ℕ) (hm : t = m * (π / 10)) (hm' : m ≤ 10) :
    ((2 * Real.cos t : ℝ) : ℂ) = fibV ^ m - fibV ^ (10 - m) := by
  have e1 : fibV ^ m = Complex.exp ((t : ℂ) * Complex.I) := by
    rw [fibV, ← Complex.exp_nat_mul, hm]; congr 1; push_cast; ring
  have e2 : -fibV ^ (10 - m) = Complex.exp (-(t : ℂ) * Complex.I) := by
    have : fibV ^ (10 - m) * -1 = fibV ^ (10 - m) * Complex.exp (-(π * Complex.I)) := by
      rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    rw [← mul_neg_one, this, fibV, ← Complex.exp_nat_mul, ← Complex.exp_add, hm, Nat.cast_sub hm']
    congr 1; push_cast; ring
  push_cast
  rw [Complex.cos, ← e1, ← e2]; ring

theorem SelfDualModularData.fibV_cyclo : fibV ^ 8 - fibV ^ 6 + fibV ^ 4 - fibV ^ 2 + 1 = 0 := by
  have h : (fibV ^ 2 + 1) * (fibV ^ 8 - fibV ^ 6 + fibV ^ 4 - fibV ^ 2 + 1) = 0 := by
    linear_combination fibV_pow10
  refine (mul_eq_zero.mp h).resolve_left fun h1 => ?_
  have h2 : fibV ^ 2 = Complex.exp (π * Complex.I / 5) := by
    rw [fibV, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h3 : Complex.exp (π * Complex.I / 5) = Complex.exp (π * Complex.I) := by
    rw [Complex.exp_pi_mul_I, ← h2]; linear_combination h1
  rw [Complex.exp_eq_exp_iff_exists_int] at h3
  obtain ⟨n, hn⟩ := h3
  have hpi : (π : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  have : (π * Complex.I) * (1 : ℂ) = (π * Complex.I) * (5 + 10 * n) := by
    linear_combination 5 * hn
  have h4 : (1 : ℤ) = 5 + 10 * n := by exact_mod_cast mul_left_cancel₀ hpi this
  omega

/-- The total dimension `D = √(2+φ)`. -/
noncomputable def fibD : ℝ := √(2 + (1 + √5) / 2)

theorem fibD_sq : fibD ^ 2 = 2 + Real.goldenRatio :=
  Real.sq_sqrt (by positivity)

theorem fibD_pos : 0 < fibD := Real.sqrt_pos.mpr (by positivity)

theorem SelfDualModularData.phi_eq_cos : Real.goldenRatio = 2 * Real.cos (π / 5) := by
  rw [Real.cos_pi_div_five, Real.goldenRatio]; ring

theorem fibD_eq_cos : fibD = 2 * Real.cos (π / 10) := by
  have hc : 0 < Real.cos (π / 10) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h : fibD ^ 2 = (2 * Real.cos (π / 10)) ^ 2 := by
    rw [fibD_sq, phi_eq_cos, show π / 5 = 2 * (π / 10) by ring, Real.cos_two_mul]; ring
  exact (pow_left_inj₀ fibD_pos.le (by positivity) (by norm_num)).mp h

theorem fibS_eq : fibS = !![1 / fibD, Real.goldenRatio / fibD; Real.goldenRatio / fibD, -1 / fibD] := by
  have h := fibD_pos.ne'
  have : (1 + √5) / (2 * fibD) = Real.goldenRatio / fibD := by
    rw [Real.goldenRatio]; field_simp
  rw [← this]; rfl

/-- Fibonacci twists `(1, exp(4πi/5))`. -/
noncomputable def fibTheta : Fin 2 → ℂ := ![1, fibV ^ 8]

theorem fibTheta_one : fibTheta 1 = Complex.exp (4 * π * Complex.I / 5) := by
  change fibV ^ 8 = _
  rw [fibV, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem fib_rel (i j : Fin 2) :
    fibTheta i * (∑ l, (fibS i l : ℂ) * fibTheta l * (fibS l j : ℂ)) * fibTheta j =
      fibV ^ 7 * (fibS i j : ℂ) := by
  have P := fibV_cyclo
  have hD : (fibD : ℂ) = fibV - fibV ^ 9 := by
    rw [fibD_eq_cos, two_cos_eq _ 1 (by push_cast; ring) (by norm_num), pow_one]
  have hphi : ((Real.goldenRatio : ℝ) : ℂ) = fibV ^ 2 - fibV ^ 8 := by
    rw [phi_eq_cos, two_cos_eq _ 2 (by push_cast; ring) (by norm_num)]
  have hD0 : (fibD : ℂ) ≠ 0 := by exact_mod_cast fibD_pos.ne'
  have t0 : fibTheta 0 = 1 := rfl
  have t1 : fibTheta 1 = fibV ^ 8 := rfl
  have s00 : ((fibS 0 0 : ℝ) : ℂ) = 1 / fibD := by rw [fibS_eq]; simp
  have s01 : ((fibS 0 1 : ℝ) : ℂ) = (fibV ^ 2 - fibV ^ 8) / fibD := by
    rw [fibS_eq, ← hphi]; simp
  have s10 : ((fibS 1 0 : ℝ) : ℂ) = (fibV ^ 2 - fibV ^ 8) / fibD := by
    rw [fibS_eq, ← hphi]; simp
  have s11 : ((fibS 1 1 : ℝ) : ℂ) = -1 / fibD := by rw [fibS_eq]; simp
  have hi : i = 0 ∨ i = 1 := by revert i; decide
  have hj : j = 0 ∨ j = 1 := by revert j; decide
  set v := fibV
  have r00 : 1 + (v ^ 2 - v ^ 8) ^ 2 * v ^ 8 = v ^ 7 * (fibD : ℂ) := by
    rw [hD]
    linear_combination (1 + v ^ 2 - v ^ 8 - 2 * v ^ 10 + v ^ 14 + v ^ 16) * P
  have r01 : v ^ 8 * (1 - v ^ 8) = v ^ 7 * (fibD : ℂ) := by rw [hD]; ring
  have r11 : v ^ 16 * ((v ^ 2 - v ^ 8) ^ 2 + v ^ 8) = -(v ^ 7 * (fibD : ℂ)) := by
    rw [hD]
    linear_combination (v ^ 8 + v ^ 10 - v ^ 16 - 2 * v ^ 18 + v ^ 22 + v ^ 24) * P
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    simp only [Fin.sum_univ_two, s00, s01, s10, s11, t0, t1] <;> field_simp
  · linear_combination r00
  · linear_combination (v ^ 2 - v ^ 8) * r01
  · linear_combination (v ^ 2 - v ^ 8) * r01
  · linear_combination r11

theorem fib_orth : fibS * fibS.transpose = 1 := by
  have h := fibD_pos.ne'
  have h2 := fibD_sq
  have h3 := Real.goldenRatio_sq
  rw [fibS_eq]
  generalize Real.goldenRatio = p at *
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
    linarith

/-- Fibonacci Verlinde formula, full table. -/
theorem fib_verlinde (i j m : Fin 2) :
    ∑ l, fibS i l * fibS j l * fibS m l / fibS 0 l = (fibFusion i j m : ℝ) := by
  have h := fibD_pos.ne'
  have hp := Real.goldenRatio_pos.ne'
  have h2 := fibD_sq
  have h3 := Real.goldenRatio_sq
  rw [fibS_eq]
  generalize Real.goldenRatio = p at *
  fin_cases i <;> fin_cases j <;> fin_cases m <;>
    simp [Fin.sum_univ_two, fibFusion] <;> field_simp <;> nlinarith

/-- **Fibonacci modular data**: `θ_τ = exp(4πi/5)`, `c = 14/5`. -/
noncomputable def fibModular : SelfDualModularData :=
  SelfDualModularData.ofReal 2 (by norm_num) fibS ![1, (1 + √5) / 2] fibFusion fibTheta (14 / 5)
    (by rw [fibS_eq]; ext i j; fin_cases i <;> fin_cases j <;> rfl)
    fib_orth
    (by rw [fibS_eq]; simpa using fibD_pos)
    (by
      have := fibD_pos.ne'
      have hp := Real.goldenRatio_pos.ne'
      rw [fibS_eq]; intro l; fin_cases l <;> simp [this, hp])
    fib_verlinde
    (by
      have := fibD_pos.ne'
      rw [fibS_eq]; intro l; fin_cases l
      · simp [this]
      · simp [this, Real.goldenRatio])
    rfl
    (by
      have hv : ‖fibV‖ = 1 := by
        rw [fibV, show (π : ℂ) * Complex.I / 10 = ((π / 10 : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      intro i; fin_cases i <;> simp [fibTheta, hv])
    (by
      intro i j
      rw [fib_rel i j, fibV, ← Complex.exp_nat_mul]
      congr 2; push_cast; ring)

/-! ## What the conditions do and do not determine -/

open Matrix in
/-- Symmetry of `S` follows from `S Sᵀ = 1` and `(S T)³ = ζ S²` with `T` symmetric and `ζ ≠ 0`. -/
theorem SelfDualModularData.transpose_eq_of_rel {n : ℕ} (A T : Matrix (Fin n) (Fin n) ℂ)
    (hT : Tᵀ = T) (ζ : ℂ) (hz : ζ ≠ 0)
    (h : A * Aᵀ = 1) (r : (A * T) ^ 3 = ζ • A ^ 2) : Aᵀ = A := by
  have h' : Aᵀ * A = 1 := mul_eq_one_comm.mp h
  have e : T * A * T * A * T = ζ • A := by
    have := congrArg (fun M => Aᵀ * M) r
    simp only [Matrix.mul_smul, pow_succ, pow_zero, one_mul, ← mul_assoc, h'] at this
    simpa [mul_assoc] using this
  have et : T * Aᵀ * T * Aᵀ * T = ζ • Aᵀ := by
    have := congrArg Matrix.transpose e
    simpa [Matrix.transpose_mul, hT, mul_assoc] using this
  set C := Aᵀ * Aᵀ with hC
  have hAC : A * C = Aᵀ := by rw [hC, ← mul_assoc, h, one_mul]
  have hCA : C * A = Aᵀ := by rw [hC, mul_assoc, h', mul_one]
  have c1 : T * Aᵀ * T * Aᵀ * T * Aᵀ = ζ • C := by rw [et, Matrix.smul_mul]
  have c2 : Aᵀ * (T * Aᵀ * T * Aᵀ * T) = ζ • C := by rw [et, Matrix.mul_smul]
  have hTC : T * C = C * T := by
    have : ζ • (T * C) = ζ • (C * T) := by
      have l : ζ • (T * C) = T * (Aᵀ * (T * Aᵀ * T * Aᵀ * T)) := by rw [c2, Matrix.mul_smul]
      have m : ζ • (C * T) = (T * Aᵀ * T * Aᵀ * T * Aᵀ) * T := by rw [c1, Matrix.smul_mul]
      rw [l, m]; simp only [mul_assoc]
    exact smul_right_injective _ hz this
  have k : T * Aᵀ * T * Aᵀ * T = C * C * (T * A * T * A * T) := by
    calc T * Aᵀ * T * Aᵀ * T = (T * C) * A * (T * C) * A * T := by
          rw [← hCA]; simp only [mul_assoc]
      _ = C * T * (A * C) * T * A * T := by rw [hTC]; simp only [mul_assoc]
      _ = C * (T * C) * A * T * A * T := by rw [hAC, ← hCA]; simp only [mul_assoc]
      _ = _ := by rw [hTC]; simp only [mul_assoc]
  rw [et, e, Matrix.mul_smul] at k
  have k2 := smul_right_injective _ hz k
  -- Aᵀ = C*C*A = C*Aᵀ
  have k3 : Aᵀ = C * Aᵀ := by simpa [mul_assoc, hCA] using k2
  have k4 : C = 1 := by
    have := congrArg (· * A) k3
    simpa [mul_assoc, h'] using this.symm
  rw [← hCA, k4, one_mul]

/-- With the Ising `S`, the twists `(1, x, -1)` satisfy the modular relation with phase `x`, for every
`x`. -/
theorem SelfDualModularData.ising_family_rel (x : ℂ) (i j : Fin 3) :
    (![1, x, -1] : Fin 3 → ℂ) i *
        (∑ l, (S_k2 i l : ℂ) * (![1, x, -1] : Fin 3 → ℂ) l * (S_k2 l j : ℂ)) *
        (![1, x, -1] : Fin 3 → ℂ) j =
      x * (S_k2 i j : ℂ) := by
  have h2 : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := by intro h; rw [h] at h2; norm_num at h2
  have h3 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by rw [pow_two]; exact h2
  fin_cases i <;> fin_cases j <;> simp [S_k2, Fin.sum_univ_three] <;> field_simp <;> norm_num [h3] <;> ring

/-- The Ising `S` admits a term for every rational `c`, so the fields of `SelfDualModularData` do not
characterize realizable modular data. -/
noncomputable def isingAny (c : ℚ) : SelfDualModularData :=
  SelfDualModularData.ofReal 3 (by norm_num) S_k2 ![1, √2, 1] (su2kFusion 2)
    ![1, Complex.exp (2 * π * Complex.I * (c : ℂ) / 8), -1] c
    S_k2_symmetric S_k2_unitary (by simp [S_k2])
    (by rw [SU2kConcrete.S_k2_eq_sine]; exact fun l => (SU2kSine.sineS_vacuum_pos 2 l).ne')
    SU2kConcrete.verlinde_k2_full su2k2Modular_dim rfl
    (by
      have : ‖Complex.exp (2 * π * Complex.I * (c : ℂ) / 8)‖ = 1 := by
        rw [show 2 * (π:ℂ) * Complex.I * (c : ℂ) / 8 = ((2*π*c/8 : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      intro i; fin_cases i
      · simp
      · simpa using this
      · simp)
    (ising_family_rel _)

end SKEFTHawking
