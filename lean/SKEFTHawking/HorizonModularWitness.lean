import Mathlib
import SKEFTHawking.SelfDualModularData
import SKEFTHawking.BHEntropyMicroscopic

/-!
# Horizon data taken from one set of modular data

`HorizonModularData` stores an S-matrix and a chiral central charge `c₋` as independent fields.
Here both come from one term of `SelfDualModularData`, whose modular relation fixes `c₋` modulo 8
through the twists.

- `SelfDualModularData.conj`, `tensor`, `double`: complex conjugate, product and `D ⊠ D̄`. The
  central charge changes sign, adds, and vanishes.
- `HorizonModularData.ofModular`: the S-matrix and `c₋` of the same modular data.
- `su2k_kaulMajumdar_horizonBC`: SU(2)_k with the Kaul–Majumdar entropy meets
  `H_HorizonBoundaryCondition` for every `k ≥ 2`, from the area `6G` on. This is about the formula, not
  about the count at a fixed level (`HorizonFixedLevelCount.lean`). SU(2)_1 is abelian and does
  not (`su2k_one_not_horizonBC`).
- `kaulMajumdar_horizonBC`: the same entropy meets the condition on every non-abelian record with a
  non-degenerate S-matrix. The condition does not tie the entropy to the category.
- `kaulMajumdar_monotoneOn_iff`: the Kaul–Majumdar entropy is monotone from `A₀` on exactly when
  `A₀ ≥ 6G`. So the area in the previous result is the smallest possible one.
- `su2k_not_anomalyMatch`, `fibonacci_not_anomalyMatch`, `ising_not_anomalyMatch`: SU(2)_k for every
  `k ≥ 1`, Fibonacci and Ising do not meet the separate requirement `8 ∣ c₋`. This does not show that
  a horizon with such data is inconsistent.
- `doubledFibonacci_witness`: the doubled Fibonacci data meet the condition with a linear entropy, and
  they meet `8 ∣ c₋` as well, with `c₋ = 0`. The entropy is chosen, not derived.

`SelfDualModularData` is numerical data that obey necessary relations. The relations do not guarantee
that a category exists. For example, `isingAny 0` has the Ising S-matrix with `c = 0`, so its anomaly
requirement holds, but it fails the Frobenius–Schur condition (`isingAny_indicator_iff`). The theorem
for Ising uses the Ising twist `exp(πi/8)`.

A stricter condition, `24 ∣ c₋`, is in `HorizonWittBoundary.lean`. Doubled data meet it as well.
-/

open Finset Matrix
open scoped Kronecker Real

namespace SKEFTHawking

namespace SelfDualModularData

/-- Complex conjugation of the modular relation for a real S-matrix. -/
theorem conj_rel {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ) (θ : Fin n → ℂ) (ζ : ℂ)
    (hS : ∀ i j, (starRingEnd ℂ) (S i j) = S i j)
    (h : (S * diagonal θ) ^ 3 = ζ • S ^ 2) :
    (S * diagonal fun i => (starRingEnd ℂ) (θ i)) ^ 3 = (starRingEnd ℂ) ζ • S ^ 2 := by
  have hS' : (starRingEnd ℂ).mapMatrix S = S := by
    ext i j; exact hS i j
  have hT : (starRingEnd ℂ).mapMatrix (diagonal θ) =
      diagonal fun i => (starRingEnd ℂ) (θ i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [diagonal_apply_ne _ hij]
  have hsq : (starRingEnd ℂ).mapMatrix (S ^ 2) = S ^ 2 := by rw [map_pow, hS']
  have hR : (starRingEnd ℂ).mapMatrix (ζ • S ^ 2) = (starRingEnd ℂ) ζ • S ^ 2 := by
    ext i j
    have := congrFun (congrFun hsq i) j
    change (starRingEnd ℂ) ((S ^ 2) i j) = (S ^ 2) i j at this
    change (starRingEnd ℂ) (ζ * (S ^ 2) i j) = (starRingEnd ℂ) ζ * (S ^ 2) i j
    rw [map_mul, this]
  have h' := congrArg (starRingEnd ℂ).mapMatrix h
  rw [map_pow, map_mul, hS', hT, hR] at h'
  exact h'

/-- The modular relation for a Kronecker product. -/
theorem tensor_rel {m n : ℕ} (S : Matrix (Fin m) (Fin m) ℂ) (T : Matrix (Fin n) (Fin n) ℂ)
    (θ : Fin m → ℂ) (η : Fin n → ℂ) (ζ ξ : ℂ)
    (hS : (S * diagonal θ) ^ 3 = ζ • S ^ 2) (hT : (T * diagonal η) ^ 3 = ξ • T ^ 2) :
    ((S ⊗ₖ T).submatrix finProdFinEquiv.symm finProdFinEquiv.symm *
      diagonal fun a => θ (finProdFinEquiv.symm a).1 * η (finProdFinEquiv.symm a).2) ^ 3 =
      (ζ * ξ) • ((S ⊗ₖ T).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) ^ 2 := by
  have hD : (diagonal fun a => θ (finProdFinEquiv.symm a).1 * η (finProdFinEquiv.symm a).2) =
      (diagonal θ ⊗ₖ diagonal η).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
    rw [diagonal_kronecker_diagonal, submatrix_diagonal_equiv]
    rfl
  rw [hD, submatrix_mul_equiv, ← mul_kronecker_mul]
  simp only [pow_succ, pow_zero, one_mul] at hS hT ⊢
  simp only [submatrix_mul_equiv, ← mul_kronecker_mul]
  rw [hS, hT, smul_kronecker, kronecker_smul, smul_smul]
  rfl

variable (D E : SelfDualModularData)

/-- Modular data with complex conjugate twists. The S-matrix is real, so it does not change. -/
noncomputable def conj : SelfDualModularData where
  toModularTensorData := D.toModularTensorData
  S_symm := D.S_symm
  S_orth := D.S_orth
  S_vacuum_pos := D.S_vacuum_pos
  S_vacuum_ne := D.S_vacuum_ne
  verlinde_eq := D.verlinde_eq
  d_eq := D.d_eq
  θ := fun i => (starRingEnd ℂ) (D.θ i)
  θ_vacuum := by rw [D.θ_vacuum, map_one]
  θ_unit := fun i => by rw [RCLike.norm_conj]; exact D.θ_unit i
  c := -D.c
  modular_rel := by
    have h := conj_rel D.S D.θ _ D.S_real D.modular_rel
    rw [← Complex.exp_conj] at h
    have e : (starRingEnd ℂ) (2 * π * Complex.I * (D.c : ℂ) / 8) =
        2 * π * Complex.I * ((-D.c : ℚ) : ℂ) / 8 := by
      rw [map_div₀, map_mul, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ratCast,
        map_ofNat, map_ofNat]
      push_cast
      ring
    rw [e] at h
    exact h

theorem im_S (i j : Fin D.n) : (D.S i j).im = 0 := Complex.conj_eq_iff_im.mp (D.S_real i j)

theorem prod_vac : finProdFinEquiv.symm (⟨0, Nat.mul_pos D.hn E.hn⟩ : Fin (D.n * E.n)) =
    (⟨0, D.hn⟩, ⟨0, E.hn⟩) := by
  rw [Equiv.symm_apply_eq]
  ext
  simp [finProdFinEquiv]

/-- Product of two sets of modular data. -/
noncomputable def tensor : SelfDualModularData where
  n := D.n * E.n
  hn := Nat.mul_pos D.hn E.hn
  S := (D.S ⊗ₖ E.S).submatrix finProdFinEquiv.symm finProdFinEquiv.symm
  d := fun a => D.d (finProdFinEquiv.symm a).1 * E.d (finProdFinEquiv.symm a).2
  N := fun a b m => D.N (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1
      (finProdFinEquiv.symm m).1 *
    E.N (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2 (finProdFinEquiv.symm m).2
  is_modular := by
    change ((D.S ⊗ₖ E.S).submatrix _ _).det ≠ 0
    rw [det_submatrix_equiv_self, det_kronecker]
    exact mul_ne_zero (pow_ne_zero _ D.is_modular) (pow_ne_zero _ E.is_modular)
  S_symm := by
    change ((D.S ⊗ₖ E.S).submatrix _ _).transpose = _
    ext a b
    simp only [transpose_apply, submatrix_apply, kroneckerMap_apply]
    rw [D.symm_apply, E.symm_apply]
  S_orth := by
    change (D.S ⊗ₖ E.S).submatrix _ _ * ((D.S ⊗ₖ E.S).submatrix _ _).transpose = 1
    rw [transpose_submatrix, submatrix_mul_equiv, ← kroneckerMap_transpose, ← mul_kronecker_mul,
      show D.S * D.S.transpose = 1 from D.S_orth, show E.S * E.S.transpose = 1 from E.S_orth,
      one_kronecker_one, submatrix_one_equiv]
  S_vacuum_pos := by
    simp only [submatrix_apply, prod_vac, kroneckerMap_apply, Complex.mul_re, D.im_S, E.im_S,
      mul_zero, sub_zero]
    exact mul_pos D.S_vacuum_pos E.S_vacuum_pos
  S_vacuum_ne := fun l => by
    simp only [submatrix_apply, prod_vac, kroneckerMap_apply]
    exact mul_ne_zero (D.S_vacuum_ne _) (E.S_vacuum_ne _)
  verlinde_eq := fun a b m => by
    simp only [submatrix_apply, prod_vac, kroneckerMap_apply, Nat.cast_mul]
    rw [D.verlinde_eq, E.verlinde_eq, sum_mul_sum, ← sum_product', univ_product_univ,
      ← Equiv.sum_comp finProdFinEquiv]
    refine sum_congr rfl fun p _ => ?_
    simp only [Equiv.symm_apply_apply]
    have h1 := D.S_vacuum_ne p.1
    have h2 := E.S_vacuum_ne p.2
    field_simp
  d_eq := fun a => by
    simp only [submatrix_apply, prod_vac, kroneckerMap_apply]
    rw [D.d_eq, E.d_eq, div_mul_div_comm]
  θ := fun a => D.θ (finProdFinEquiv.symm a).1 * E.θ (finProdFinEquiv.symm a).2
  θ_vacuum := by rw [prod_vac, D.θ_vacuum, E.θ_vacuum, one_mul]
  θ_unit := fun a => by rw [norm_mul, D.θ_unit, E.θ_unit, one_mul]
  c := D.c + E.c
  modular_rel := by
    have h := tensor_rel D.S E.S D.θ E.θ _ _ D.modular_rel E.modular_rel
    rw [← Complex.exp_add] at h
    have e : 2 * π * Complex.I * (D.c : ℂ) / 8 + 2 * π * Complex.I * (E.c : ℂ) / 8 =
        2 * π * Complex.I * ((D.c + E.c : ℚ) : ℂ) / 8 := by push_cast; ring
    rw [e] at h
    exact h

/-- The product of the data with their complex conjugate. -/
noncomputable def double : SelfDualModularData := D.tensor D.conj

theorem double_c : D.double.c = 0 := by
  change D.c + -D.c = 0
  ring

end SelfDualModularData

open SelfDualModularData BHEntropyMicroscopic SKEFTHawking.SU2kSine

namespace BHEntropyMicroscopic

/-- Horizon data whose S-matrix and central charge belong to the same modular data. -/
noncomputable def HorizonModularData.ofModular (D : SelfDualModularData) : HorizonModularData where
  md :=
    { n := D.n
      hn := D.hn
      S := fun i j => (D.S i j).re
      d := fun i => (D.d i).re
      N := D.N }
  c_minus := (D.c : ℝ)

theorem HorizonModularData.ofModular_modularInvariant (D : SelfDualModularData) :
    (HorizonModularData.ofModular D).modularInvariant := by
  intro h
  apply D.is_modular
  let R : Matrix (Fin D.n) (Fin D.n) ℝ := Matrix.of fun i j => (D.S i j).re
  have hS : D.S = Complex.ofRealHom.mapMatrix R := by
    ext i j
    exact Complex.ext rfl (D.im_S i j)
  have hR : R.det = 0 := h
  have hdet : (Complex.ofRealHom.mapMatrix R).det = 0 := by
    rw [← RingHom.map_det, hR, map_zero]
  exact (congrArg Matrix.det hS).trans hdet

/-- The anomaly requirement is a statement about dimensions and twists: the normalized Gauss sum
is 1. -/
theorem HorizonModularData.anomalyMatch_iff_gauss_sum (D : SelfDualModularData) :
    (HorizonModularData.ofModular D).anomalyMatch ↔
      D.S D.vac D.vac * ∑ l, D.d l ^ 2 * D.θ l = 1 := by
  rw [D.gauss_sum, Complex.exp_eq_one_iff]
  have hπ : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  change (∃ k : ℤ, (D.c : ℝ) = 8 * (k : ℝ)) ↔ _
  refine exists_congr fun k => ⟨fun h => ?_, fun h => ?_⟩
  · have h' : (D.c : ℂ) = 8 * k := by exact_mod_cast congrArg Complex.ofReal h
    rw [h']; ring
  · have h' : (D.c : ℂ) = 8 * k := by
      apply mul_left_cancel₀ hπ
      linear_combination 8 * h
    exact_mod_cast h'

/-- A central charge strictly between 0 and 8 is not a multiple of 8. -/
theorem not_anomalyMatch_of_c_between {D : SelfDualModularData} (h0 : 0 < D.c) (h8 : D.c < 8) :
    ¬ (HorizonModularData.ofModular D).anomalyMatch := by
  rintro ⟨k, hk⟩
  change (D.c : ℝ) = 8 * (k : ℝ) at hk
  have hk' : D.c = 8 * (k : ℚ) := by exact_mod_cast hk
  rw [hk'] at h0 h8
  have h1 : (0 : ℚ) < k := by linarith
  have h2 : (k : ℚ) < 1 := by linarith
  have h1' : 0 < k := by exact_mod_cast h1
  have h2' : k < 1 := by exact_mod_cast h2
  omega

/-- **SU(2)_k does not meet `8 ∣ c₋` at any level `k ≥ 1`**, because `0 < 3k/(k+2) < 3`. -/
theorem su2k_not_anomalyMatch {k : ℕ} (hk : 0 < k) :
    ¬ (HorizonModularData.ofModular (su2kModular k)).anomalyMatch := by
  have hc : (su2kModular k).c = 3 * k / (k + 2) := rfl
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  refine not_anomalyMatch_of_c_between ?_ ?_
  · rw [hc]; positivity
  · rw [hc, div_lt_iff₀ (by positivity)]; linarith

/-- Fibonacci, with its own central charge `14/5`, does not meet `8 ∣ c₋`. -/
theorem fibonacci_not_anomalyMatch : ¬ (HorizonModularData.ofModular fibModular).anomalyMatch := by
  have hc : fibModular.c = 14 / 5 := rfl
  exact not_anomalyMatch_of_c_between (by rw [hc]; norm_num) (by rw [hc]; norm_num)

/-- Ising, with its own central charge `1/2`, does not meet `8 ∣ c₋`. -/
theorem ising_not_anomalyMatch : ¬ (HorizonModularData.ofModular isingModular).anomalyMatch := by
  have hc : isingModular.c = 1 / 2 := rfl
  exact not_anomalyMatch_of_c_between (by rw [hc]; norm_num) (by rw [hc]; norm_num)

/-- Doubled modular data meet `8 ∣ c₋`, because `c₋ = 0`. -/
theorem double_anomalyMatch (D : SelfDualModularData) :
    (HorizonModularData.ofModular D.double).anomalyMatch :=
  ⟨0, by
    change ((D.double.c : ℚ) : ℝ) = 8 * ((0 : ℤ) : ℝ)
    rw [D.double_c]; norm_num⟩

/-- The horizon record `H` has the number of objects and the quantum dimensions of the modular data
`D`. The unit, the dominant object and the Immirzi parameter are not compared. -/
def Describes (H : HorizonMTCBC) (D : SelfDualModularData) : Prop :=
  ∃ h : H.num_objects = D.n, ∀ a, ((H.quantum_dim a : ℝ) : ℂ) = D.d (Fin.cast h a)

/-- Any modular data meet the horizon boundary condition with the linear entropy, on every horizon
record that has a quantum dimension above 1. `H` need not be related to `D`: `Describes` states that
relation. The entropy `κA` is chosen here. -/
theorem linear_horizonBC (D : SelfDualModularData) (H : HorizonMTCBC) (hd : 1 < H.d_max) (A₀ : ℝ) :
    H_HorizonBoundaryCondition H (HorizonModularData.ofModular D)
      (fun H A => H.areaLawKappa * A) A₀ where
  positivity := fun _ hA => mul_nonneg H.areaLawKappa_nonneg hA.le
  areaLeading := Real.log_pos hd
  areaLaw := ⟨_, Real.log_pos hd, tendsto_linear_entropy _⟩
  secondLaw := fun _ _ _ _ hA => mul_le_mul_of_nonneg_left hA H.areaLawKappa_nonneg
  modularInvariant := HorizonModularData.ofModular_modularInvariant _

/-- Quantum dimensions of Fibonacci. -/
noncomputable def fibDims : Fin 2 → ℝ := ![1, Real.goldenRatio]

theorem fibDims_pos (i : Fin 2) : 0 < fibDims i := by
  fin_cases i
  · exact one_pos
  · exact Real.goldenRatio_pos

theorem fibDims_le (i : Fin 2) : fibDims i ≤ Real.goldenRatio := by
  fin_cases i
  · exact Real.one_lt_goldenRatio.le
  · exact le_rfl

/-- Horizon record of the doubled Fibonacci data: dimensions `1, φ, φ, φ²`. -/
noncomputable def doubledFibonacciHorizon : HorizonMTCBC where
  num_objects := 2 * 2
  num_pos := by norm_num
  quantum_dim := fun a => fibDims (finProdFinEquiv.symm a).1 * fibDims (finProdFinEquiv.symm a).2
  quantum_dim_pos := fun a => mul_pos (fibDims_pos _) (fibDims_pos _)
  unit_obj := finProdFinEquiv (0, 0)
  quantum_dim_unit := by
    rw [Equiv.symm_apply_apply]; exact one_mul 1
  d_max := Real.goldenRatio ^ 2
  d_max_attained := ⟨finProdFinEquiv (1, 1), by
    rw [Equiv.symm_apply_apply, pow_two]; rfl⟩
  d_max_upper := fun a => by
    rw [pow_two]
    exact mul_le_mul (fibDims_le _) (fibDims_le _) (fibDims_pos _).le Real.goldenRatio_pos.le
  dominant_obj := finProdFinEquiv (1, 1)
  γ_immirzi := 1
  γ_pos := one_pos

theorem doubledFibonacci_describes : Describes doubledFibonacciHorizon fibModular.double := by
  have key : ∀ i : Fin 2, ((fibDims i : ℝ) : ℂ) = fibModular.d i := by
    intro i
    fin_cases i <;> rfl
  refine ⟨rfl, fun a => ?_⟩
  change ((fibDims _ * fibDims _ : ℝ) : ℂ) = _
  rw [Complex.ofReal_mul, key, key]
  rfl

/-- **Doubled Fibonacci meets the condition and `8 ∣ c₋`.** The record has its dimensions, and the
S-matrix and `c₋ = 0` are those of the same data. -/
theorem doubledFibonacci_witness (A₀ : ℝ) :
    Describes doubledFibonacciHorizon fibModular.double ∧
      H_HorizonBoundaryCondition doubledFibonacciHorizon
        (HorizonModularData.ofModular fibModular.double) (fun H A => H.areaLawKappa * A) A₀ ∧
      (HorizonModularData.ofModular fibModular.double).anomalyMatch :=
  ⟨doubledFibonacci_describes, linear_horizonBC _ _ (by
    have := Real.one_lt_goldenRatio
    change 1 < Real.goldenRatio ^ 2
    nlinarith) _, double_anomalyMatch _⟩

/-! ## The Kaul–Majumdar entropy and monotonicity -/

/-- The Kaul–Majumdar entropy is monotone once `A/(4G) ≥ 3/2`. -/
theorem kaulMajumdar_monotoneOn {G_N : ℝ} (hG : 0 < G_N) (c0 : ℝ) :
    MonotoneOn (fun A => kaulMajumdarS A G_N c0) (Set.Ici (6 * G_N)) := by
  intro A hA B hB hAB
  have hA' : 6 * G_N ≤ A := hA
  have h4 : 0 < 4 * G_N := by positivity
  have hApos : 0 < A := by linarith
  have hBpos : 0 < B := by linarith
  have hx : 0 < A / (4 * G_N) := div_pos hApos h4
  have hy : 0 < B / (4 * G_N) := div_pos hBpos h4
  have hx32 : 3 / 2 ≤ A / (4 * G_N) := by rw [le_div_iff₀ h4]; linarith
  have hxy : A / (4 * G_N) ≤ B / (4 * G_N) := by gcongr
  change kaulMajumdarS A G_N c0 ≤ kaulMajumdarS B G_N c0
  unfold kaulMajumdarS
  generalize A / (4 * G_N) = x at *
  generalize B / (4 * G_N) = y at *
  have hlog : Real.log y - Real.log x ≤ y / x - 1 := by
    rw [← Real.log_div hy.ne' hx.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hy hx)
  have h2 : 3 / 2 * (y / x - 1) ≤ y - x := by
    have e : y / x - 1 = (y - x) / x := by field_simp
    rw [e, mul_div_assoc', div_le_iff₀ hx]
    nlinarith
  linarith

/-- **The Kaul–Majumdar entropy is monotone from `A₀` on exactly when `A₀ ≥ 6G`.** For
`0 < A < 6G` the entropy decreases with the area, because `(3/2) log x` grows faster than `x` for
`x < 3/2`. These are a few Planck areas, where a formula for large areas is not
expected to hold. -/
theorem kaulMajumdar_monotoneOn_iff {G_N : ℝ} (hG : 0 < G_N) (c0 A₀ : ℝ) :
    MonotoneOn (fun A => kaulMajumdarS A G_N c0) (Set.Ici A₀) ↔ 6 * G_N ≤ A₀ := by
  refine ⟨fun h => ?_, fun h => (kaulMajumdar_monotoneOn hG c0).mono (Set.Ici_subset_Ici.2 h)⟩
  by_contra hlt
  rw [not_le] at hlt
  have h4 : 0 < 4 * G_N := by positivity
  set A := max A₀ (4 * G_N)
  have hA6 : A < 6 * G_N := max_lt hlt (by linarith)
  have hA4 : 4 * G_N ≤ A := le_max_right _ _
  have hle : kaulMajumdarS A G_N c0 ≤ kaulMajumdarS (6 * G_N) G_N c0 :=
    h (le_max_left _ _ : A₀ ≤ A) hlt.le hA6.le
  have hx : 0 < A / (4 * G_N) := div_pos (h4.trans_le hA4) h4
  have hx32 : A / (4 * G_N) < 3 / 2 := by rw [div_lt_iff₀ h4]; linarith
  have hy : 6 * G_N / (4 * G_N) = 3 / 2 := by field_simp; norm_num
  unfold kaulMajumdarS at hle
  rw [hy] at hle
  generalize A / (4 * G_N) = x at hx hx32 hle
  have hlog := Real.log_lt_sub_one_of_pos (show 0 < x / (3 / 2) by positivity)
    (by rw [Ne, div_eq_one_iff_eq (by norm_num)]; exact hx32.ne)
  rw [Real.log_div hx.ne' (by norm_num)] at hlog
  linarith

/-- The Kaul–Majumdar entropy is non-negative at all positive areas exactly when
`c₀ ≥ -(3/2)(1 - log(3/2)) ≈ -0.892`. -/
theorem kaulMajumdar_nonneg_iff {G_N c0 : ℝ} (hG : 0 < G_N) :
    (∀ A, 0 < A → 0 ≤ kaulMajumdarS A G_N c0) ↔ -(3 / 2) * (1 - Real.log (3 / 2)) ≤ c0 := by
  constructor
  · intro h
    have h6 := h (6 * G_N) (by linarith)
    unfold kaulMajumdarS at h6
    have e : 6 * G_N / (4 * G_N) = 3 / 2 := by field_simp; norm_num
    rw [e] at h6
    linarith
  · intro h A hA
    unfold kaulMajumdarS
    have hx : 0 < A / (4 * G_N) := by positivity
    generalize A / (4 * G_N) = x at hx
    have h3 := Real.log_le_sub_one_of_pos (show 0 < x / (3 / 2) by positivity)
    rw [Real.log_div hx.ne' (by norm_num)] at h3
    linarith

/-- The constant of the singlet count, `kmConstant ≈ -0.082`, is in the range of
`kaulMajumdar_nonneg_iff`. -/
theorem kmConstant_ge : -(3 / 2) * (1 - Real.log (3 / 2)) ≤ kmConstant := by
  have h1 : Real.log (3 / 2) ≤ 1 / 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    linarith
  have h2 : 0 ≤ Real.log (2 * Real.log 2) :=
    Real.log_nonneg (by linarith [Real.log_two_gt_d9])
  have h3 : Real.log π ≤ 2 * Real.log 2 := by
    rw [← Real.log_rpow two_pos]
    exact Real.log_le_log Real.pi_pos (by norm_num; exact Real.pi_le_four)
  have h4 := Real.log_two_lt_d9
  unfold kmConstant
  linarith

/-- The Kaul–Majumdar entropy follows the area law with coefficient `1/(4G)`. -/
theorem kaulMajumdar_tendsto_area_law {G_N : ℝ} (hG : 0 < G_N) (c0 : ℝ) :
    Filter.Tendsto (fun A => kaulMajumdarS A G_N c0 / A) Filter.atTop (nhds (1 / (4 * G_N))) := by
  have h4 : 0 < 4 * G_N := by positivity
  have hx : Filter.Tendsto (fun A : ℝ => A / (4 * G_N)) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.atTop_div_const h4
  have h1 := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hx
  have h2 : Filter.Tendsto (fun A : ℝ => c0 / A) Filter.atTop (nhds 0) :=
    Filter.tendsto_id.const_div_atTop c0
  have h3 := ((h1.const_mul (3 / 2 / (4 * G_N))).const_sub (1 / (4 * G_N))).add h2
  simp only [mul_zero, sub_zero, add_zero] at h3
  refine h3.congr' ((Filter.eventually_gt_atTop 0).mono fun A hA => ?_)
  have hA' := hA.ne'
  simp only [Function.comp, id, kaulMajumdarS]
  field_simp

/-- Quantum dimensions of SU(2)_k: `sin((j+1)π/(k+2)) / sin(π/(k+2))`. -/
noncomputable def su2kDims (k : ℕ) (j : Fin (k + 1)) : ℝ := sineS k 0 j / sineS k 0 0

/-- Horizon record of SU(2)_k. -/
noncomputable def su2kHorizon (k : ℕ) : HorizonMTCBC where
  num_objects := k + 1
  num_pos := k.succ_pos
  quantum_dim := su2kDims k
  quantum_dim_pos := fun a => div_pos (sineS_vacuum_pos k a) (sineS_vacuum_pos k 0)
  unit_obj := 0
  quantum_dim_unit := div_self (sineS_vacuum_pos k 0).ne'
  d_max := Finset.univ.sup' Finset.univ_nonempty (su2kDims k)
  d_max_attained := by
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (su2kDims k)
    exact ⟨a, ha.symm⟩
  d_max_upper := fun a => Finset.le_sup' (su2kDims k) (Finset.mem_univ a)
  dominant_obj := 0
  γ_immirzi := 1
  γ_pos := one_pos

theorem su2kHorizon_describes (k : ℕ) : Describes (su2kHorizon k) (su2kModular k) :=
  ⟨rfl, fun _ => rfl⟩

/-- For `k ≥ 2` the spin-1/2 object of SU(2)_k has dimension `2 cos(π/(k+2)) > 1`. -/
theorem one_lt_su2kHorizon_d_max {k : ℕ} (hk : 2 ≤ k) : 1 < (su2kHorizon k).d_max := by
  refine lt_of_lt_of_le ?_ ((su2kHorizon k).d_max_upper (⟨1, by omega⟩ : Fin (k + 1)))
  change 1 < su2kDims k ⟨1, by omega⟩
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rw [su2kDims, one_lt_div (sineS_vacuum_pos k 0), sineS_apply, sineS_apply]
  have hs : 0 < √(2 / ((k : ℝ) + 2)) := by positivity
  refine mul_lt_mul_of_pos_left ?_ hs
  set x := π / ((k : ℝ) + 2)
  have hx0 : 0 < x := by positivity
  have hx4 : x ≤ π / 4 := by
    apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
  have e1 : (((0 : Fin (k + 1)) : ℕ) + 1 : ℝ) * (((0 : Fin (k + 1)) : ℕ) + 1 : ℝ) * π / ((k : ℝ) + 2) = x := by
    simp [x]
  have e2 : (((0 : Fin (k + 1)) : ℕ) + 1 : ℝ) * (((⟨1, by omega⟩ : Fin (k + 1)) : ℕ) + 1 : ℝ) * π /
      ((k : ℝ) + 2) = 2 * x := by
    simp only [x, Fin.val_zero, Nat.cast_zero, Nat.cast_one]; ring
  rw [e1, e2]
  exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)

/-- The Kaul–Majumdar entropy meets the condition, from the area `6G` on, for every horizon record with
a quantum dimension above 1 and every modular datum with non-degenerate S-matrix. -/
theorem kaulMajumdar_horizonBC {H : HorizonMTCBC} {M : HorizonModularData} (hd : 1 < H.d_max)
    (hM : M.modularInvariant) {G_N c0 : ℝ} (hG : 0 < G_N)
    (hc : -(3 / 2) * (1 - Real.log (3 / 2)) ≤ c0) :
    H_HorizonBoundaryCondition H M (fun _ A => kaulMajumdarS A G_N c0) (6 * G_N) where
  positivity := (kaulMajumdar_nonneg_iff hG).2 hc
  areaLeading := Real.log_pos hd
  areaLaw := ⟨1 / (4 * G_N), by positivity, kaulMajumdar_tendsto_area_law hG c0⟩
  secondLaw := kaulMajumdar_monotoneOn hG c0
  modularInvariant := hM

/-- **SU(2)_k with the Kaul–Majumdar entropy meets the horizon boundary condition for every `k ≥ 2`,**
from the area `6G` on, with the constant of the singlet count. The record and the S-matrix are those of
SU(2)_k. The entropy part uses only that this record is not abelian (`kaulMajumdar_horizonBC`).

Kaul and Majumdar derive the formula for large `k` and large area together. At a fixed `k` the count of
spin-1/2 punctures has no logarithm for large area (`HorizonFixedLevelCount.lean`). So for a fixed `k`
this theorem is about the formula, not about the count at that level. -/
theorem su2k_kaulMajumdar_horizonBC {k : ℕ} (hk : 2 ≤ k) {G_N : ℝ} (hG : 0 < G_N) :
    Describes (su2kHorizon k) (su2kModular k) ∧
      H_HorizonBoundaryCondition (su2kHorizon k) (HorizonModularData.ofModular (su2kModular k))
        (fun _ A => kaulMajumdarS A G_N kmConstant) (6 * G_N) :=
  ⟨su2kHorizon_describes k, kaulMajumdar_horizonBC (one_lt_su2kHorizon_d_max hk)
    (HorizonModularData.ofModular_modularInvariant _) hG kmConstant_ge⟩

theorem sineS_one_row (a : Fin 2) : sineS 1 0 a = sineS 1 0 0 := by
  rw [← SU2kConcrete.S_k1_eq_sine]
  fin_cases a <;> simp [S_k1]

/-- SU(2)_1 is abelian, so it does not meet the condition with any entropy. -/
theorem su2k_one_not_horizonBC (M : HorizonModularData) (S_horizon : HorizonMTCBC → ℝ → ℝ) (A₀ : ℝ) :
    ¬ H_HorizonBoundaryCondition (su2kHorizon 1) M S_horizon A₀ :=
  abelian_MTC_falsifies_H_HorizonBoundaryCondition _ _ _ fun a =>
    (div_eq_one_iff_eq (sineS_vacuum_pos 1 0).ne').2 (sineS_one_row a)

end BHEntropyMicroscopic

end SKEFTHawking
