/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE of
https://github.com/hyllios/lean_dft; a copy is at docs/third-party/lean_dft-Apache-2.0.txt.
Authors: Miguel A. L. Marques

This file is `QM/Schrodinger/Kinetic.lean` of lean_dft (commit 3f73d0f5) and remains under
that licence. lean_dft ships no NOTICE file.
Changes from the original, all forced by the PhysLib revision pinned here, where unitary
conjugation is `LinearIsometryEquiv.unitaryConj u A` rather than `LinearPMap.unitaryConj A u`:
the definition of `kineticSA` and the calls to `unitaryConj_isSelfAdjoint`,
`mem_unitaryConj_domain_iff` and `unitaryConj_apply` (here `unitaryConj_map_apply`) use the
pinned names and argument order. Both conventions denote `u A u⁻¹` with `u` the inverse
Fourier transform, so `kineticSA` is the same operator. Statements and all other proofs are
unchanged.
-/
import Physlib.QuantumMechanics.SpaceDQuantumSystem
import Physlib.QuantumMechanics.HilbertSpaces.SpaceD.Fourier
import Physlib.QuantumMechanics.HilbertSpaces.SpaceD.SobolevSubmodule
import Physlib.QuantumMechanics.Operators.SpectralTheory.SelfAdjoint

/-!
# The kinetic energy is essentially self-adjoint

For a particle of mass `m` in `ℝ^d`, Physlib's `kineticOperator` is `T = (2m)⁻¹ Σ_i p_i²` with
`p_i = -iℏ∂_i` on the Schwartz functions. In Fourier space it is multiplication by the symbol
`k(ξ) = (2πℏ)² ‖ξ‖² / 2m` (Mathlib's convention `𝓕 f(ξ) = ∫ e^{-2πi⟨x,ξ⟩} f(x) dx`).

## Main definitions

* `SpaceDQuantumSystem.kineticSymbol`: the symbol `k(ξ)`.
* `SpaceDQuantumSystem.kineticSA`: the self-adjoint operator `𝓕⁻¹ M_k 𝓕`.

## Main results

* `fourier_kineticCLM`: `𝓕 (T f) = k · 𝓕 f` for Schwartz `f`.
* `kineticSA_isSelfAdjoint`, `kineticOperator_le_kineticSA`.
* `kineticOperator_closure_eq`: the closure of `T` is `𝓕⁻¹ M_k 𝓕`.
* `kineticOperator_isEssentiallySelfAdjoint`: **`T` is essentially self-adjoint**.
* `kineticOperator_closure_domain`: the domain of the closure is the Sobolev space `H²`.
* `inner_kineticOperator_eq_sum`, `kineticOperator_nonneg`: `⟨ψ, Tψ⟩ = (2m)⁻¹ Σ_i ‖p_i ψ‖² ≥ 0`.
-/

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem

namespace QM.Schrodinger

open MeasureTheory SchwartzMap SpaceDHilbertSpace LinearPMap Complex Constants
open scoped FourierTransform

variable {d : ℕ} (Q : SpaceDQuantumSystem d)

/-! ### The symbol -/

/-- The symbol of the kinetic energy, `k(ξ) = (2πℏ)² ‖ξ‖² / 2m`. -/
noncomputable def _root_.QuantumMechanics.SpaceDQuantumSystem.kineticSymbol (ξ : Space d) : ℂ :=
  (((2 * Real.pi * ℏ) ^ 2 / (2 * Q.m) * ‖ξ‖ ^ 2 : ℝ) : ℂ)

lemma _root_.QuantumMechanics.SpaceDQuantumSystem.kineticSymbol_hasTemperateGrowth : Q.kineticSymbol.HasTemperateGrowth := by
  unfold kineticSymbol; fun_prop

/-- The symbol of `p_i`, `2πℏ ξ_i`. -/
noncomputable def momentumSymbol (i : Fin d) (ξ : Space d) : ℂ :=
  ((2 * Real.pi * ℏ * inner ℝ ξ (Space.basis i) : ℝ) : ℂ)

lemma momentumSymbol_hasTemperateGrowth (i : Fin d) :
    (momentumSymbol (d := d) i).HasTemperateGrowth := by
  unfold momentumSymbol; fun_prop

/-- `p_i f = -iℏ ∂_i f`. -/
lemma momentumCLM_eq_smul (i : Fin d) (f : 𝓢(Space d, ℂ)) :
    𝐩 i f = (-I * ℏ) • LineDeriv.lineDerivOp (Space.basis i) f := by
  ext x
  simp [momentumCLM_apply, Space.deriv, lineDerivOp_apply, f.differentiableAt.lineDeriv_eq_fderiv]

/-- `𝓕 (p_i f) = 2πℏ ξ_i 𝓕 f`. -/
lemma fourier_momentumCLM (i : Fin d) (f : 𝓢(Space d, ℂ)) :
    𝓕 (𝐩 i f) = smulLeftCLM ℂ (momentumSymbol i) (𝓕 f) := by
  rw [momentumCLM_eq_smul, FourierSMul.fourier_smul, fourier_lineDerivOp_eq]
  ext ξ
  rw [_root_.smul_apply, _root_.smul_apply,
    smulLeftCLM_apply_apply (momentumSymbol_hasTemperateGrowth i),
    smulLeftCLM_apply_apply (by fun_prop)]
  simp only [momentumSymbol, smul_eq_mul, Complex.real_smul]
  push_cast
  ring_nf
  rw [I_sq]
  ring

lemma sum_momentumSymbol_sq (ξ : Space d) :
    ∑ i, momentumSymbol i ξ * momentumSymbol i ξ = ((2 * Real.pi * ℏ) ^ 2 * ‖ξ‖ ^ 2 : ℝ) := by
  have h := (Space.basis (d := d)).sum_inner_mul_inner ξ ξ
  have hr : ∑ i, inner ℝ ξ (Space.basis i) ^ 2 = ‖ξ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm (Space.basis i) ξ]; ring
  have hc : (((2 * Real.pi * ℏ) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, (((2 * Real.pi * ℏ) ^ 2 * inner ℝ ξ (Space.basis i) ^ 2 : ℝ) : ℂ) := by
    rw [← hr, Finset.mul_sum]; push_cast; rfl
  rw [hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [momentumSymbol]
  push_cast; ring

/-- `𝓕 (T f) = k · 𝓕 f` for Schwartz `f`. -/
lemma _root_.QuantumMechanics.SpaceDQuantumSystem.fourier_kineticCLM (f : 𝓢(Space d, ℂ)) :
    𝓕 (Q.kineticCLM f) = smulLeftCLM ℂ Q.kineticSymbol (𝓕 f) := by
  have h1 : Q.kineticCLM f = ((2 * Q.m)⁻¹ : ℝ) • ∑ i, 𝐩 i (𝐩 i f) := by
    simp [kineticCLM, dotProduct]
  have h2 : ∀ g : 𝓢(Space d, ℂ), 𝓕 g = fourierTransformCLM ℂ g := fun _ => rfl
  rw [h1, h2, ContinuousLinearMap.map_smul_of_tower, map_sum]
  simp_rw [← h2, fourier_momentumCLM]
  ext ξ
  simp only [_root_.smul_apply, _root_.sum_apply,
    smulLeftCLM_apply_apply (momentumSymbol_hasTemperateGrowth _),
    smulLeftCLM_apply_apply Q.kineticSymbol_hasTemperateGrowth, smul_eq_mul, Complex.real_smul]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, sum_momentumSymbol_sq, kineticSymbol]
  push_cast
  ring

/-! ### The self-adjoint realization `𝓕⁻¹ M_k 𝓕` -/

/-- The self-adjoint kinetic operator `𝓕⁻¹ M_k 𝓕`, with maximal domain. -/
noncomputable def _root_.QuantumMechanics.SpaceDQuantumSystem.kineticSA : SpaceDHilbertSpace d →ₗ.[ℂ] SpaceDHilbertSpace d :=
  (fourierUnitary d).symm.unitaryConj (𝓜 volume Q.kineticSymbol)

lemma _root_.QuantumMechanics.SpaceDQuantumSystem.kineticSymbol_continuous : Continuous Q.kineticSymbol := by
  unfold kineticSymbol; fun_prop

lemma _root_.QuantumMechanics.SpaceDQuantumSystem.kineticSA_isSelfAdjoint : IsSelfAdjoint Q.kineticSA :=
  LinearPMap.unitaryConj_isSelfAdjoint
    (mulOperator_isSelfAdjoint_ofReal Q.kineticSymbol_continuous.aestronglyMeasurable
      (by funext ξ; simp only [Function.comp_apply, kineticSymbol, Complex.conj_ofReal])) _

lemma schwartzIncl_coe_ae (g : 𝓢(Space d, ℂ)) :
    (schwartzIncl volume g : Space d → ℂ) =ᵐ[volume] g :=
  coeFn_toLp g (p := 2) (by norm_num) volume

lemma _root_.QuantumMechanics.SpaceDQuantumSystem.mem_mulOperator_domain_schwartz (g : 𝓢(Space d, ℂ)) :
    schwartzIncl volume g ∈ (𝓜 volume Q.kineticSymbol).domain := by
  rw [mem_mulOperator_domain_iff]
  refine (memHS_coe (ψ := schwartzIncl volume (smulLeftCLM ℂ Q.kineticSymbol g))).ae_eq ?_
  filter_upwards [schwartzIncl_coe_ae g, schwartzIncl_coe_ae (smulLeftCLM ℂ Q.kineticSymbol g)]
    with ξ h1 h2
  rw [h2, Pi.smul_apply', h1, smulLeftCLM_apply_apply Q.kineticSymbol_hasTemperateGrowth]

lemma _root_.QuantumMechanics.SpaceDQuantumSystem.mulOperator_schwartz (g : 𝓢(Space d, ℂ)) :
    𝓜 volume Q.kineticSymbol ⟨schwartzIncl volume g, Q.mem_mulOperator_domain_schwartz g⟩ =
      schwartzIncl volume (smulLeftCLM ℂ Q.kineticSymbol g) := by
  rw [SpaceDHilbertSpace.ext_iff]
  filter_upwards [mulOperator_apply_ae (μ := volume) (f := Q.kineticSymbol)
      ⟨schwartzIncl volume g, Q.mem_mulOperator_domain_schwartz g⟩,
    schwartzIncl_coe_ae g, schwartzIncl_coe_ae (smulLeftCLM ℂ Q.kineticSymbol g)] with ξ h0 h1 h2
  rw [h0, h2, Pi.smul_apply', h1, smulLeftCLM_apply_apply Q.kineticSymbol_hasTemperateGrowth]

lemma _root_.QuantumMechanics.SpaceDQuantumSystem.mem_kineticSA_domain_schwartz (f : 𝓢(Space d, ℂ)) :
    schwartzIncl volume f ∈ Q.kineticSA.domain := by
  change _ ∈ ((fourierUnitary d).symm.unitaryConj (𝓜 volume Q.kineticSymbol)).domain
  rw [LinearIsometryEquiv.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm, fourierUnitary_apply,
    schwartzIncl_fourier_eq]
  exact Q.mem_mulOperator_domain_schwartz _

lemma _root_.QuantumMechanics.SpaceDQuantumSystem.kineticSA_schwartz (f : 𝓢(Space d, ℂ)) :
    Q.kineticSA ⟨schwartzIncl volume f, Q.mem_kineticSA_domain_schwartz f⟩ =
      schwartzIncl volume (Q.kineticCLM f) := by
  refine (LinearIsometryEquiv.unitaryConj_map_apply (u := (fourierUnitary d).symm) (A := 𝓜 volume Q.kineticSymbol)
    ⟨_, Q.mem_kineticSA_domain_schwartz f⟩).trans ?_
  have h : (fourierUnitary d).symm.symm (schwartzIncl volume f) = schwartzIncl volume (𝓕 f) := by
    rw [LinearIsometryEquiv.symm_symm, fourierUnitary_apply, schwartzIncl_fourier_eq]
  simp_rw [h]
  rw [Q.mulOperator_schwartz, ← fourier_kineticCLM, fourierUnitary_symm_apply,
    fourierInv_schwartzIncl_fourier]

/-! ### `T ⊆ 𝓕⁻¹ M_k 𝓕` -/

lemma _root_.QuantumMechanics.SpaceDQuantumSystem.kineticOperator_domain : (kineticOperator (Q := Q)).domain = SchwartzSubmodule d := by
  rw [kineticOperator_eq]
  exact momentumSqOperator_domain_eq

lemma _root_.QuantumMechanics.SpaceDQuantumSystem.kineticOperator_schwartz (f : 𝓢(Space d, ℂ)) (hf : schwartzIncl volume f ∈
    (kineticOperator (Q := Q)).domain) :
    kineticOperator (Q := Q) ⟨schwartzIncl volume f, hf⟩ =
      schwartzIncl volume (Q.kineticCLM f) := by
  have hp : ∀ (i : Fin d) (g : 𝓢(Space d, ℂ)) (x : (𝓟 i).domain),
      (x : SpaceDHilbertSpace d) = schwartzIncl volume g → 𝓟 i x = schwartzIncl volume (𝐩 i g) := by
    intro i g x hx
    have : x = schwartzEquiv volume g := by
      ext1; rw [hx, SchwartzSubmodule.schwartzEquiv_apply_coe]
    rw [this, momentumOperator_apply, LinearEquiv.symm_apply_apply,
      SchwartzSubmodule.schwartzEquiv_apply_coe]
  have hcomp : ∀ (i : Fin d) (x : ((𝓟 i).comp (𝓟 i) (momentumOperator_range i)).domain),
      (x : SpaceDHilbertSpace d) = schwartzIncl volume f →
        (𝓟 i).comp (𝓟 i) (momentumOperator_range i) x = schwartzIncl volume (𝐩 i (𝐩 i f)) := by
    intro i x hx
    exact hp i _ _ (hp i f ⟨x, x.2⟩ hx)
  simp only [kineticOperator_eq, LinearPMap.smul_apply, momentumSqOperator_eq, LinearPMap.sum_apply]
  rw [Finset.sum_congr rfl fun i _ => hcomp i _ rfl, ← map_sum,
    show Q.kineticCLM f = ((2 * Q.m)⁻¹ : ℝ) • ∑ i, 𝐩 i (𝐩 i f) by simp [kineticCLM, dotProduct],
    ContinuousLinearMap.map_smul_of_tower, Complex.coe_smul]
  rfl

/-- `T ⊆ 𝓕⁻¹ M_k 𝓕`. -/
lemma _root_.QuantumMechanics.SpaceDQuantumSystem.kineticOperator_le_kineticSA : kineticOperator (Q := Q) ≤ Q.kineticSA := by
  refine ⟨fun x hx => ?_, fun x y hxy => ?_⟩
  · rw [kineticOperator_domain] at hx
    obtain ⟨f, rfl⟩ := hx
    exact Q.mem_kineticSA_domain_schwartz f
  · have hx : (x : SpaceDHilbertSpace d) ∈ SchwartzSubmodule d := by
      rw [← kineticOperator_domain (Q := Q)]; exact x.2
    obtain ⟨f, hf⟩ := hx
    have ex : x = ⟨schwartzIncl volume f, hf ▸ x.2⟩ := by ext1; exact hf.symm
    have ey : y = ⟨schwartzIncl volume f, Q.mem_kineticSA_domain_schwartz f⟩ := by
      ext1; rw [← hxy, ← hf]; rfl
    rw [ex, ey, kineticOperator_schwartz, kineticSA_schwartz]

/-! ### Schwartz functions are a core for `𝓕⁻¹ M_k 𝓕` -/

/-- The weight `(1 + ‖ξ‖²)⁻¹`. -/
noncomputable def invWeight (ξ : Space d) : ℂ := (((1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ)

lemma invWeight_hasTemperateGrowth : (invWeight (d := d)).HasTemperateGrowth := by
  unfold invWeight; fun_prop

lemma invWeight_eq (ξ : Space d) : invWeight ξ = ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ)⁻¹ := by
  rw [invWeight, Real.rpow_neg_one]; push_cast; rfl

lemma norm_invWeight_le (ξ : Space d) : ‖invWeight ξ‖ ≤ 1 := by
  rw [invWeight_eq, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact inv_le_one_of_one_le₀ (by nlinarith [norm_nonneg ξ])

lemma _root_.QuantumMechanics.SpaceDQuantumSystem.norm_kineticSymbol_mul_invWeight_le (ξ : Space d) :
    ‖Q.kineticSymbol ξ * invWeight ξ‖ ≤ (2 * Real.pi * ℏ) ^ 2 / (2 * Q.m) := by
  have hc : 0 ≤ (2 * Real.pi * ℏ) ^ 2 / (2 * Q.m) := by have := Q.m_pos; positivity
  rw [kineticSymbol, invWeight_eq, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_assoc]
  refine mul_le_of_le_one_right hc ?_
  rw [← div_eq_mul_inv, div_le_one (by positivity)]
  linarith

lemma invWeight_mul_weight' (ξ : Space d) : invWeight ξ * ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) = 1 := by
  rw [invWeight_eq, inv_mul_cancel₀]
  exact_mod_cast (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne'

lemma _root_.QuantumMechanics.SpaceDQuantumSystem.mem_mulOperator_of_mem_kineticSA {χ : SpaceDHilbertSpace d} (hχ : χ ∈ Q.kineticSA.domain) :
    fourierUnitary d χ ∈ (𝓜 volume Q.kineticSymbol).domain := by
  have := (LinearIsometryEquiv.mem_unitaryConj_domain_iff (u := (fourierUnitary d).symm) (A := 𝓜 volume Q.kineticSymbol)).mp hχ
  rwa [LinearIsometryEquiv.symm_symm] at this

lemma _root_.QuantumMechanics.SpaceDQuantumSystem.kineticSA_apply (χ : Q.kineticSA.domain) :
    Q.kineticSA χ = (fourierUnitary d).symm
      (𝓜 volume Q.kineticSymbol ⟨fourierUnitary d χ, Q.mem_mulOperator_of_mem_kineticSA χ.2⟩) :=
  LinearIsometryEquiv.unitaryConj_map_apply (u := (fourierUnitary d).symm) (A := 𝓜 volume Q.kineticSymbol) χ

/-- If `𝓕 χ = (1 + ‖ξ‖²)⁻¹ y`, then `‖K χ‖ ≤ (2πℏ)²/2m ‖y‖`. -/
lemma _root_.QuantumMechanics.SpaceDQuantumSystem.norm_kineticSA_le (χ : Q.kineticSA.domain) {y : SpaceDHilbertSpace d}
    (h : (fourierUnitary d (χ : SpaceDHilbertSpace d) : Space d → ℂ) =ᵐ[volume]
      invWeight (d := d) • ⇑y) :
    ‖Q.kineticSA χ‖ ≤ (2 * Real.pi * ℏ) ^ 2 / (2 * Q.m) * ‖y‖ := by
  rw [kineticSA_apply, LinearIsometryEquiv.norm_map]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [mulOperator_apply_ae (μ := volume) (f := Q.kineticSymbol)
    ⟨fourierUnitary d χ, Q.mem_mulOperator_of_mem_kineticSA χ.2⟩, h] with ξ h1 h2
  rw [h1, Pi.smul_apply', h2, Pi.smul_apply', smul_eq_mul, smul_eq_mul, ← mul_assoc, norm_mul]
  exact mul_le_mul_of_nonneg_right (Q.norm_kineticSymbol_mul_invWeight_le ξ) (norm_nonneg _)

/-- If `𝓕 χ = (1 + ‖ξ‖²)⁻¹ y`, then `‖χ‖ ≤ ‖y‖`. -/
lemma norm_le_of_fourier_eq {χ y : SpaceDHilbertSpace d}
    (h : (fourierUnitary d χ : Space d → ℂ) =ᵐ[volume] invWeight (d := d) • ⇑y) : ‖χ‖ ≤ ‖y‖ := by
  rw [← (fourierUnitary d).norm_map]
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := 1) ?_).trans_eq (one_mul _)
  filter_upwards [h] with ξ h2
  rw [h2, Pi.smul_apply', smul_eq_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_invWeight_le ξ) (norm_nonneg _)

/-- The weight `1 + ‖ξ‖²`. -/
noncomputable def weight (ξ : Space d) : ℂ := ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ)

lemma invWeight_mul_weight (ξ : Space d) : invWeight ξ * weight ξ = 1 := invWeight_mul_weight' ξ

/-- If `k a ∈ L²` for `a ∈ L²`, then `(1 + ‖ξ‖²) a ∈ L²`. -/
lemma _root_.QuantumMechanics.SpaceDQuantumSystem.memHS_weight_smul (a : SpaceDHilbertSpace d) (hK : MemHS (Q.kineticSymbol • ⇑a) volume) :
    MemHS (weight (d := d) • ⇑a) volume := by
  set c : ℂ := ((2 * Q.m / (2 * Real.pi * ℏ) ^ 2 : ℝ) : ℂ)
  have hcc : ∀ ξ, c * Q.kineticSymbol ξ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    intro ξ
    have : (2 * Real.pi * ℏ) ^ 2 ≠ 0 := by have := ℏ_pos; positivity
    simp only [c, kineticSymbol]
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp
  have hW : weight (d := d) • ⇑a = ⇑a + c • (Q.kineticSymbol • ⇑a) := by
    funext ξ
    change weight ξ * a ξ = a ξ + c * (Q.kineticSymbol ξ * a ξ)
    rw [← mul_assoc, hcc]
    simp only [weight]; push_cast; ring
  rw [hW]; exact (memHS_coe (ψ := a)).add (hK.const_smul c)

open Filter Topology in
/-- **Schwartz functions are a core**: every `φ` in the domain of `K = 𝓕⁻¹ M_k 𝓕` is the limit of
Schwartz functions `g_n` with `T g_n → K φ`. -/
lemma _root_.QuantumMechanics.SpaceDQuantumSystem.exists_schwartz_tendsto (φ : Q.kineticSA.domain) :
    ∃ g : ℕ → 𝓢(Space d, ℂ), Tendsto (fun n => schwartzIncl volume (g n)) atTop (𝓝 φ) ∧
      Tendsto (fun n => schwartzIncl volume (Q.kineticCLM (g n))) atTop (𝓝 (Q.kineticSA φ)) := by
  set u := fourierUnitary d
  set a := u φ
  have hK : MemHS (Q.kineticSymbol • ⇑a) volume := Q.mem_mulOperator_of_mem_kineticSA φ.2
  have hb := Q.memHS_weight_smul a hK
  set b : SpaceDHilbertSpace d := SpaceDHilbertSpace.mk hb
  -- Schwartz functions approximating `b`.
  obtain ⟨x, hx, hxb⟩ := mem_closure_iff_seq_limit.mp ((SchwartzSubmodule.dense d volume) b)
  choose g0 hg0 using hx
  set s : ℕ → 𝓢(Space d, ℂ) := fun n => smulLeftCLM ℂ invWeight (g0 n)
  refine ⟨fun n => 𝓕⁻ (s n), ?_⟩
  have hu : ∀ n, u (schwartzIncl volume (𝓕⁻ (s n))) = schwartzIncl volume (s n) := fun n => by
    simp only [u, fourierUnitary_apply, schwartzIncl_fourier_eq,
      FourierInvPair.fourier_fourierInv_eq]
  -- The key a.e. identity `𝓕 (g_n - φ) = (1 + ‖ξ‖²)⁻¹ (x_n - b)`.
  have hae : ∀ n, (u (schwartzIncl volume (𝓕⁻ (s n)) - φ) : Space d → ℂ) =ᵐ[volume]
      invWeight (d := d) • ⇑(x n - b) := fun n => by
    rw [_root_.map_sub, hu]
    filter_upwards [Lp.coeFn_sub (schwartzIncl volume (s n)) a, Lp.coeFn_sub (x n) b,
      schwartzIncl_coe_ae (s n), coeFn_mk hb, hg0 n ▸ schwartzIncl_coe_ae (g0 n)]
      with ξ h1 h2 h3 h4 h5
    rw [h1, Pi.sub_apply, h3, Pi.smul_apply', h2, Pi.sub_apply, h4, h5, Pi.smul_apply',
      smulLeftCLM_apply_apply invWeight_hasTemperateGrowth, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      mul_sub, ← mul_assoc, invWeight_mul_weight, one_mul]
  have hxb' : Tendsto (fun n => ‖x n - b‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hxb
  constructor
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => norm_le_of_fourier_eq (hae n)) hxb'
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hmem : ∀ n, schwartzIncl volume (𝓕⁻ (s n)) - (φ : SpaceDHilbertSpace d) ∈
        Q.kineticSA.domain := fun n =>
      Q.kineticSA.domain.sub_mem (Q.mem_kineticSA_domain_schwartz _) φ.2
    have heq : ∀ n, schwartzIncl volume (Q.kineticCLM (𝓕⁻ (s n))) - Q.kineticSA φ =
        Q.kineticSA ⟨_, hmem n⟩ := fun n => by
      rw [← kineticSA_schwartz, ← LinearPMap.map_sub]
      rfl
    simp_rw [heq]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => Q.norm_kineticSA_le ⟨_, hmem n⟩ (hae n))
      ?_
    simpa using hxb'.const_mul ((2 * Real.pi * ℏ) ^ 2 / (2 * Q.m))

/-! ### Essential self-adjointness -/

lemma _root_.QuantumMechanics.SpaceDQuantumSystem.kineticOperator_isClosable : (kineticOperator (Q := Q)).IsClosable :=
  Q.kineticSA_isSelfAdjoint.isClosed.isClosable.leIsClosable Q.kineticOperator_le_kineticSA

open Filter Topology in
/-- **The closure of `T` is `𝓕⁻¹ M_k 𝓕`.** -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.kineticOperator_closure_eq : (kineticOperator (Q := Q)).closure = Q.kineticSA := by
  have hcl := Q.kineticSA_isSelfAdjoint.isClosed
  refine le_antisymm ?_ ?_
  · exact hcl.closure_eq ▸ hcl.isClosable.closure_mono Q.kineticOperator_le_kineticSA
  · refine le_of_le_graph ?_
    rw [← Q.kineticOperator_isClosable.graph_closure_eq_closure_graph]
    intro p hp
    obtain ⟨φ, hφ1, hφ2⟩ := (mem_graph_iff _).mp hp
    obtain ⟨g, h1, h2⟩ := Q.exists_schwartz_tendsto φ
    have hp' : p = ((φ : SpaceDHilbertSpace d), Q.kineticSA φ) := by
      ext <;> simp [hφ1, hφ2]
    rw [hp']
    refine mem_closure_of_tendsto (h1.prodMk_nhds h2) (Eventually.of_forall fun n => ?_)
    have hn : schwartzIncl volume (g n) ∈ (kineticOperator (Q := Q)).domain := by
      rw [kineticOperator_domain]; exact ⟨g n, rfl⟩
    exact (mem_graph_iff _).mpr ⟨⟨_, hn⟩, rfl, Q.kineticOperator_schwartz (g n) hn⟩

/-- **The kinetic energy is essentially self-adjoint** on the Schwartz functions. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.kineticOperator_isEssentiallySelfAdjoint :
    (kineticOperator (Q := Q)).IsEssentiallySelfAdjoint := by
  rw [isEssentiallySelfAdjoint_def, kineticOperator_closure_eq]
  exact Q.kineticSA_isSelfAdjoint

/-! ### The domain is `H²` -/

lemma memLp_invWeight : MemLp (invWeight (d := d)) ⊤ volume :=
  memLp_top_of_bound invWeight_hasTemperateGrowth.1.continuous.aestronglyMeasurable 1
    (ae_of_all _ norm_invWeight_le)

lemma weight_hasTemperateGrowth : (weight (d := d)).HasTemperateGrowth := by
  unfold weight; fun_prop

lemma invWeight_mul_weight_fun : invWeight (d := d) * weight = fun _ => 1 := by
  funext ξ; exact invWeight_mul_weight ξ

/-- `(1 + ‖ξ‖²)⁻¹ f` as an `L²` element, and its tempered distribution. -/
lemma toTemperedDistribution_invWeight_smul (f : SpaceDHilbertSpace d) :
    (((memLp_invWeight (d := d)).toLp _ • f : Lp ℂ 2 volume) : 𝓢'(Space d, ℂ)) =
      TemperedDistribution.smulLeftCLM ℂ invWeight (f : 𝓢'(Space d, ℂ)) :=
  Lp.toTemperedDistribution_smul_eq (p := ⊤) invWeight_hasTemperateGrowth memLp_invWeight f

lemma coeFn_invWeight_smul (f : SpaceDHilbertSpace d) :
    (((memLp_invWeight (d := d)).toLp _ • f : Lp ℂ 2 volume) : Space d → ℂ) =ᵐ[volume]
      invWeight (d := d) • ⇑f := by
  filter_upwards [Lp.coeFn_lpSMul (r := 2) ((memLp_invWeight (d := d)).toLp _) f,
    (memLp_invWeight (d := d)).coeFn_toLp] with ξ h1 h2
  rw [h1, Pi.smul_apply', h2, Pi.smul_apply']

lemma sobolev_weight_eq :
    (fun x : Space d => (((1 + ‖x‖ ^ 2) ^ ((2 : ℝ) / 2) : ℝ) : ℂ)) = weight := by
  funext x; simp [weight]

/-- **The domain of `𝓕⁻¹ M_k 𝓕` is the Sobolev space `H²`.** -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.kineticSA_domain : Q.kineticSA.domain = SobolevSubmodule d 2 := by
  ext ψ
  have hdom : ψ ∈ Q.kineticSA.domain ↔ MemHS (Q.kineticSymbol • ⇑(fourierUnitary d ψ)) volume :=
    ⟨Q.mem_mulOperator_of_mem_kineticSA, fun h =>
      (LinearIsometryEquiv.mem_unitaryConj_domain_iff (u := (fourierUnitary d).symm) (A := 𝓜 volume Q.kineticSymbol)).mpr
        (by rwa [LinearIsometryEquiv.symm_symm])⟩
  rw [hdom, mem_sobolevSubmodule_iff,
    TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier,
    Lp.fourier_toTemperedDistribution_eq, sobolev_weight_eq]
  set a := fourierUnitary d ψ
  have ha : 𝓕 ψ = a := rfl
  rw [ha]
  have hinj := LinearMap.ker_eq_bot.mp
    (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := (volume : Measure (Space d))) (p := 2))
  constructor
  · intro hk
    have hb := Q.memHS_weight_smul a hk
    refine ⟨SpaceDHilbertSpace.mk hb, ?_⟩
    have hab : a = (memLp_invWeight (d := d)).toLp _ • SpaceDHilbertSpace.mk hb := by
      rw [SpaceDHilbertSpace.ext_iff]
      filter_upwards [coeFn_invWeight_smul (SpaceDHilbertSpace.mk hb), coeFn_mk hb] with ξ h1 h2
      rw [h1, Pi.smul_apply', h2, Pi.smul_apply', smul_eq_mul, smul_eq_mul, ← mul_assoc,
        invWeight_mul_weight, one_mul]
    conv_lhs => rw [hab]
    rw [toTemperedDistribution_invWeight_smul,
      TemperedDistribution.smulLeftCLM_smulLeftCLM_apply invWeight_hasTemperateGrowth
        weight_hasTemperateGrowth, invWeight_mul_weight_fun, TemperedDistribution.smulLeftCLM_const,
      one_smul]
  · rintro ⟨f', hf'⟩
    have h1 : (a : 𝓢'(Space d, ℂ)) =
        (((memLp_invWeight (d := d)).toLp _ • f' : Lp ℂ 2 volume) : 𝓢'(Space d, ℂ)) := by
      rw [toTemperedDistribution_invWeight_smul, ← hf',
        TemperedDistribution.smulLeftCLM_smulLeftCLM_apply weight_hasTemperateGrowth
          invWeight_hasTemperateGrowth, mul_comm, invWeight_mul_weight_fun,
        TemperedDistribution.smulLeftCLM_const, one_smul]
    have h2 : a = (memLp_invWeight (d := d)).toLp _ • f' := hinj h1
    have hC : MemHS ((((2 * Real.pi * ℏ) ^ 2 / (2 * Q.m) : ℝ) : ℂ) • ⇑f') volume :=
      (memHS_coe (ψ := f')).const_smul _
    refine hC.mono (Q.kineticSymbol_continuous.aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable a)) ?_
    have h4 := coeFn_invWeight_smul f'
    rw [← h2] at h4
    filter_upwards [h4] with ξ h3
    change ‖Q.kineticSymbol ξ * a ξ‖ ≤ ‖(((2 * Real.pi * ℏ) ^ 2 / (2 * Q.m) : ℝ) : ℂ) * f' ξ‖
    rw [h3, Pi.smul_apply', smul_eq_mul, ← mul_assoc, norm_mul (_ * _), norm_mul (((_ : ℝ) : ℂ))]
    refine mul_le_mul_of_nonneg_right ((Q.norm_kineticSymbol_mul_invWeight_le ξ).trans ?_)
      (norm_nonneg (f' ξ))
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self _

/-- The domain of the closure of the kinetic energy is `H²`. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.kineticOperator_closure_domain :
    (kineticOperator (Q := Q)).closure.domain = SobolevSubmodule d 2 := by
  rw [kineticOperator_closure_eq, kineticSA_domain]

/-! ### The quadratic form -/

lemma _root_.QuantumMechanics.SpaceDQuantumSystem.kineticCLM_eq_sum (f : 𝓢(Space d, ℂ)) :
    Q.kineticCLM f = ((2 * Q.m)⁻¹ : ℝ) • ∑ i, 𝐩 i (𝐩 i f) := by
  simp [kineticCLM, dotProduct]

/-- `‖p_i f‖ = ℏ ‖∂_i f‖`. -/
lemma norm_schwartzIncl_momentumCLM (i : Fin d) (f : 𝓢(Space d, ℂ)) :
    ‖schwartzIncl volume (𝐩 i f)‖ =
      ℏ * ‖schwartzIncl volume (LineDeriv.lineDerivOp (Space.basis (d := d) i) f)‖ := by
  rw [momentumCLM_eq_smul, _root_.map_smul, norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos ℏ_pos]

/-- `⟨f, T f⟩ = (2m)⁻¹ Σ_i ‖p_i f‖² = ℏ²/2m Σ_i ‖∂_i f‖²` for Schwartz `f`
(see `norm_schwartzIncl_momentumCLM`). -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.inner_kineticOperator_eq_sum (f : 𝓢(Space d, ℂ))
    (hf : schwartzIncl volume f ∈ (kineticOperator (Q := Q)).domain) :
    inner ℂ (schwartzIncl volume f) (kineticOperator (Q := Q) ⟨schwartzIncl volume f, hf⟩) =
      (((2 * Q.m)⁻¹ * ∑ i, ‖schwartzIncl volume (𝐩 i f)‖ ^ 2 : ℝ) : ℂ) := by
  have hi : ∀ i, inner ℂ (schwartzIncl volume f) (schwartzIncl volume (𝐩 i (𝐩 i f))) =
      ((‖schwartzIncl volume (𝐩 i f)‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    have h := momentumCLM_inner (d := d) i f (𝐩 i f)
    simp only [SpaceDHilbertSpace.SchwartzSubmodule.schwartzEquiv_apply_coe] at h
    rw [← h, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  rw [kineticOperator_schwartz, kineticCLM_eq_sum, ContinuousLinearMap.map_smul_of_tower, map_sum,
    RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, inner_sum,
    Finset.sum_congr rfl fun i _ => hi i]
  push_cast
  rfl

/-- **The kinetic energy is nonnegative**: `re ⟨ψ, T ψ⟩ ≥ 0`. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.kineticOperator_nonneg (ψ : (kineticOperator (Q := Q)).domain) :
    0 ≤ (inner ℂ (ψ : SpaceDHilbertSpace d) (kineticOperator (Q := Q) ψ)).re := by
  have hψ : (ψ : SpaceDHilbertSpace d) ∈ SchwartzSubmodule d := by
    rw [← kineticOperator_domain (Q := Q)]; exact ψ.2
  obtain ⟨f, hf⟩ := hψ
  have e : ψ = ⟨schwartzIncl volume f, hf ▸ ψ.2⟩ := by ext1; exact hf.symm
  rw [e, inner_kineticOperator_eq_sum, Complex.ofReal_re]
  have := Q.m_pos
  positivity

end QM.Schrodinger
