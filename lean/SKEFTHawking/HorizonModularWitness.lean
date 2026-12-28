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
- `su2k_not_horizonBC`, `fibonacci_not_horizonBC`, `ising_not_horizonBC`: SU(2)_k for every
  `k ≥ 1`, Fibonacci and Ising violate `H_HorizonBoundaryCondition`, for every horizon record and
  every entropy function, because `c₋` is not a multiple of 8. This is a statement about the
  requirement `8 ∣ c₋`. It does not show that a horizon with such data is inconsistent.
- `doubledFibonacci_witness`: the doubled Fibonacci data satisfy all five requirements, with the
  dimensions, the S-matrix and `c₋ = 0` belonging together. The entropy is chosen, not derived.
- `kaulMajumdar_not_horizonBC`: the full Kaul–Majumdar entropy violates the condition, which asks for
  monotonicity at every area. It is monotone from `A/(4G) = 3/2` on (`kaulMajumdar_monotoneOn`).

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

open SelfDualModularData BHEntropyMicroscopic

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

/-- A central charge strictly between 0 and 8 violates the horizon boundary condition, for every
horizon record and every entropy function. -/
theorem not_horizonBC_of_c_between {D : SelfDualModularData} (h0 : 0 < D.c) (h8 : D.c < 8)
    (H : HorizonMTCBC) (S_horizon : HorizonMTCBC → ℝ → ℝ) :
    ¬ H_HorizonBoundaryCondition H (HorizonModularData.ofModular D) S_horizon := by
  intro h
  obtain ⟨k, hk⟩ := h.anomalyMatch
  change (D.c : ℝ) = 8 * (k : ℝ) at hk
  have hk' : D.c = 8 * (k : ℚ) := by exact_mod_cast hk
  rw [hk'] at h0 h8
  have h1 : (0 : ℚ) < k := by linarith
  have h2 : (k : ℚ) < 1 := by linarith
  have h1' : 0 < k := by exact_mod_cast h1
  have h2' : k < 1 := by exact_mod_cast h2
  omega

/-- **SU(2)_k violates the horizon boundary condition at every level `k ≥ 1`**, because
`0 < 3k/(k+2) < 3`. -/
theorem su2k_not_horizonBC {k : ℕ} (hk : 0 < k) (H : HorizonMTCBC)
    (S_horizon : HorizonMTCBC → ℝ → ℝ) :
    ¬ H_HorizonBoundaryCondition H (HorizonModularData.ofModular (su2kModular k)) S_horizon := by
  have hc : (su2kModular k).c = 3 * k / (k + 2) := rfl
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  refine not_horizonBC_of_c_between ?_ ?_ H S_horizon
  · rw [hc]; positivity
  · rw [hc, div_lt_iff₀ (by positivity)]; linarith

/-- Fibonacci, with its own central charge `14/5`, violates the horizon boundary condition. -/
theorem fibonacci_not_horizonBC (H : HorizonMTCBC) (S_horizon : HorizonMTCBC → ℝ → ℝ) :
    ¬ H_HorizonBoundaryCondition H (HorizonModularData.ofModular fibModular) S_horizon := by
  have hc : fibModular.c = 14 / 5 := rfl
  exact not_horizonBC_of_c_between (by rw [hc]; norm_num) (by rw [hc]; norm_num) H S_horizon

/-- Ising, with its own central charge `1/2`, violates the horizon boundary condition. -/
theorem ising_not_horizonBC (H : HorizonMTCBC) (S_horizon : HorizonMTCBC → ℝ → ℝ) :
    ¬ H_HorizonBoundaryCondition H (HorizonModularData.ofModular isingModular) S_horizon := by
  have hc : isingModular.c = 1 / 2 := rfl
  exact not_horizonBC_of_c_between (by rw [hc]; norm_num) (by rw [hc]; norm_num) H S_horizon

/-- The horizon record `H` has the number of objects and the quantum dimensions of the modular data
`D`. The unit, the dominant object and the Immirzi parameter are not compared. -/
def Describes (H : HorizonMTCBC) (D : SelfDualModularData) : Prop :=
  ∃ h : H.num_objects = D.n, ∀ a, ((H.quantum_dim a : ℝ) : ℂ) = D.d (Fin.cast h a)

/-- Doubled modular data satisfy the horizon boundary condition with the linear entropy, on every
horizon record that has a quantum dimension above 1. `H` need not be related to `D`: `Describes` states
that relation. The entropy `κA` is chosen here. The condition does not derive it from the modular
data, and `areaLeading` constrains only `d_max`. -/
theorem double_horizonBC (D : SelfDualModularData) (H : HorizonMTCBC) (hd : 1 < H.d_max) :
    H_HorizonBoundaryCondition H (HorizonModularData.ofModular D.double)
      (fun H A => H.areaLawKappa * A) where
  positivity := fun A hA => mul_nonneg H.areaLawKappa_nonneg hA
  areaLeading := Real.log_pos hd
  secondLaw := fun _ _ hA => mul_le_mul_of_nonneg_left hA H.areaLawKappa_nonneg
  modularInvariant := HorizonModularData.ofModular_modularInvariant _
  anomalyMatch := ⟨0, by
    change ((D.double.c : ℚ) : ℝ) = 8 * ((0 : ℤ) : ℝ)
    rw [D.double_c]; norm_num⟩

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

/-- The doubled Fibonacci data satisfy all five requirements, with the linear entropy. -/
theorem doubledFibonacci_horizonBC :
    H_HorizonBoundaryCondition doubledFibonacciHorizon
      (HorizonModularData.ofModular fibModular.double) (fun H A => H.areaLawKappa * A) :=
  double_horizonBC fibModular doubledFibonacciHorizon (by
    have := Real.one_lt_goldenRatio
    change 1 < Real.goldenRatio ^ 2
    nlinarith)

/-- **The horizon boundary condition can be met by data from one source.** The record has the
dimensions of doubled Fibonacci, and the S-matrix and `c₋` are those of the same data. -/
theorem doubledFibonacci_witness :
    Describes doubledFibonacciHorizon fibModular.double ∧
      H_HorizonBoundaryCondition doubledFibonacciHorizon
        (HorizonModularData.ofModular fibModular.double) (fun H A => H.areaLawKappa * A) :=
  ⟨doubledFibonacci_describes, doubledFibonacci_horizonBC⟩

/-! ## The Kaul–Majumdar entropy and monotonicity -/

/-- **The Kaul–Majumdar entropy does not satisfy the horizon boundary condition**, for any horizon
record, any modular data and any constant `c₀`. The condition asks for monotonicity in all areas,
and `x - (3/2) log x` is larger at `x = 1` than at `x = 2`, with `x = A/(4G)`. Both areas are positive,
so the failure does not come from the value of `Real.log` at or below zero. They are a few Planck
areas, where a formula for large areas is not expected to hold. -/
theorem kaulMajumdar_not_horizonBC (H : HorizonMTCBC) (M : HorizonModularData) {G_N : ℝ}
    (hG : 0 < G_N) (c0 : ℝ) :
    ¬ H_HorizonBoundaryCondition H M (fun _ A => kaulMajumdarS A G_N c0) := by
  intro h
  have h1 : kaulMajumdarS (4 * G_N) G_N c0 ≤ kaulMajumdarS (2 * (4 * G_N)) G_N c0 :=
    h.secondLaw (by linarith)
  have h4 : (4 * G_N) ≠ 0 := by positivity
  unfold kaulMajumdarS at h1
  rw [div_self h4, mul_div_assoc, div_self h4, Real.log_one, mul_one] at h1
  have := Real.log_two_gt_d9
  linarith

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

end BHEntropyMicroscopic

end SKEFTHawking
