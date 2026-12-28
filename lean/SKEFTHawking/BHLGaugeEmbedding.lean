import SKEFTHawking.Basic
import Mathlib

/-!
# The top-quark bilinear as a Higgs doublet

In top-quark condensation the Higgs field is a bound state of the quark doublet `ψ_L` and the
right-handed top quark `t_R`. This file proves the kinematic statements that this needs, and one
estimate from the quark-loop approximation.

1. **Fermion bilinears.** The bilinears `ψ̄Mψ` of two-component fields, `n_L` left-handed and `n_R`
   right-handed, form a space of dimension `(2 n_L + 2 n_R)²`. One quark doublet and one singlet
   without colour give 36. Pairs `ψψ` are not counted.
2. **Quantum numbers.** With `Q = T₃ + Y` the bilinear `t̄_R ψ_L` has hypercharge `-1/2`. Its
   conjugate `iσ₂(t̄_R ψ_L)*` transforms as the Higgs doublet, with hypercharge `+1/2`. The
   bilinear of the right-handed bottom quark has `+1/2` without a conjugation. The transformations
   are global, and the components of the fields are commuting numbers.
3. **Cutoff.** In the quark-loop approximation the formula of Pagels and Stokar connects the top
   mass, the electroweak scale and the cutoff. The observed values need a cutoff above `10¹³` GeV.

In the same approximation the scalar bound state has twice the mass of the top quark, for a
regulator that is invariant under shifts of the loop momentum. `ScalarBubble` proves the factor
`p² + 4m²` in the inverse propagator (`inverseProp_of_gap_of_shift`). The continuation to the pole
is not proved. With the full one-loop running of the couplings, Bardeen, Hill and Lindner find a top
mass of 218 GeV and a Higgs mass of 239 GeV at a cutoff of `10¹⁹` GeV, as quoted in Table I of
Cvetič's review. A lower cutoff gives larger masses in that table. All of them are above the
measured ones, so the pointlike model is excluded. The running is not formalized.

Hill's extended bound state (arXiv:2503.21518) takes the Higgs mass and the Yukawa coupling as
inputs. Its output is the mass of the binding boson. It is not formalized.

## References

- Bardeen, Hill, Lindner, Phys. Rev. D 41, 1647 (1990)
- Cvetič, Rev. Mod. Phys. 71, 513 (1999), arXiv:hep-ph/9702381
- Pagels, Stokar, Phys. Rev. D 20, 2947 (1979)
-/

noncomputable section

open Real Matrix

namespace SKEFTHawking.BHLGaugeEmbedding

/-! ## 1. The space of fermion bilinears -/

/-- Numbers of weak doublets, right-handed singlets, colours and generations. -/
structure BHLConfig where
  n_doublet : ℕ
  n_singlet : ℕ
  n_color : ℕ
  n_gen : ℕ
  n_doublet_pos : 0 < n_doublet
  n_singlet_pos : 0 < n_singlet
  n_color_pos : 0 < n_color
  n_gen_pos : 0 < n_gen

/-- One doublet and one singlet, without colour and generations. -/
def minimalBHLConfig : BHLConfig where
  n_doublet := 1
  n_singlet := 1
  n_color := 1
  n_gen := 1
  n_doublet_pos := by decide
  n_singlet_pos := by decide
  n_color_pos := by decide
  n_gen_pos := by decide

/-- The number of left-handed two-component fields. -/
def leftFields (cfg : BHLConfig) : ℕ := 2 * cfg.n_doublet * cfg.n_color * cfg.n_gen

/-- The number of right-handed two-component fields. -/
def rightFields (cfg : BHLConfig) : ℕ := cfg.n_singlet * cfg.n_color * cfg.n_gen

/-- The components of all fields: a spinor index and a field index for each chirality. -/
abbrev ChiralIndex (cfg : BHLConfig) : Type :=
  (Fin 2 × Fin (leftFields cfg)) ⊕ (Fin 2 × Fin (rightFields cfg))

/-- The dimension of the space of bilinears `ψ̄ M ψ`, where `M` is any matrix on the components. -/
def bhlBilinearBasisDim (cfg : BHLConfig) : ℕ :=
  Module.finrank ℂ (Matrix (ChiralIndex cfg) (ChiralIndex cfg) ℂ)

theorem bhlBilinearBasisDim_eq (cfg : BHLConfig) :
    bhlBilinearBasisDim cfg = (2 * (leftFields cfg + rightFields cfg)) ^ 2 := by
  simp only [bhlBilinearBasisDim, Module.finrank_matrix, Module.finrank_self, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin]
  ring

/-- The count by blocks: four components for each pair of fields of equal chirality, and `1 + 3` for
each pair of opposite chirality, once for `L̄R` and once for `R̄L`. In the usual basis these are a
vector, and a scalar with a tensor of definite duality. The theorem proves only the count, not the
Lorentz types. -/
theorem bhlBilinearBasisDim_blocks (cfg : BHLConfig) :
    bhlBilinearBasisDim cfg = 4 * leftFields cfg ^ 2 + 4 * rightFields cfg ^ 2
      + 2 * ((1 + 3) * (leftFields cfg * rightFields cfg)) := by
  rw [bhlBilinearBasisDim_eq]
  ring

/-- One doublet and one singlet without colour have 36 bilinears. -/
theorem bhlBilinearBasisDim_minimal : bhlBilinearBasisDim minimalBHLConfig = 36 := by
  rw [bhlBilinearBasisDim_eq]
  rfl

/-! ## 2. Quantum numbers of the top bilinear -/

/-- The hypercharge of a field with electric charge `Q` and third component `T₃` of the weak
isospin, in the convention `Q = T₃ + Y`. -/
def hyperchargeOf (Q T₃ : ℚ) : ℚ := Q - T₃

/-- The hypercharge of the quark doublet, from its upper component. -/
def quarkDoubletHypercharge : ℚ := hyperchargeOf (2 / 3) (1 / 2)

/-- The hypercharge of the right-handed top quark. -/
def topSingletHypercharge : ℚ := hyperchargeOf (2 / 3) 0

/-- The hypercharge of the right-handed bottom quark. -/
def bottomSingletHypercharge : ℚ := hyperchargeOf (-1 / 3) 0

/-- Both components of the quark doublet give the same hypercharge. -/
theorem quarkDoubletHypercharge_eq_lower :
    quarkDoubletHypercharge = hyperchargeOf (-1 / 3) (-1 / 2) := by
  norm_num [quarkDoubletHypercharge, hyperchargeOf]

/-- The bilinear `t̄_R ψ_L` has hypercharge `-1/2`, the opposite of the Higgs doublet. -/
theorem topBilinear_hypercharge :
    quarkDoubletHypercharge - topSingletHypercharge = -1 / 2 := by
  norm_num [quarkDoubletHypercharge, topSingletHypercharge, hyperchargeOf]

/-- The bilinear `b̄_R ψ_L` has hypercharge `+1/2`, the same as the Higgs doublet. -/
theorem bottomBilinear_hypercharge :
    quarkDoubletHypercharge - bottomSingletHypercharge = 1 / 2 := by
  norm_num [quarkDoubletHypercharge, bottomSingletHypercharge, hyperchargeOf]

/-- The phase of a field of hypercharge `Y` under the U(1) rotation by `θ`. -/
def hyperchargePhase (Y : ℚ) (θ : ℝ) : ℂ := Complex.exp (((Y : ℝ) * θ : ℝ) * Complex.I)

theorem star_hyperchargePhase (Y : ℚ) (θ : ℝ) :
    star (hyperchargePhase Y θ) = hyperchargePhase (-Y) θ := by
  simp only [hyperchargePhase, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  congr 1
  push_cast
  ring

theorem hyperchargePhase_mul (Y Z : ℚ) (θ : ℝ) :
    hyperchargePhase Y θ * hyperchargePhase Z θ = hyperchargePhase (Y + Z) θ := by
  simp only [hyperchargePhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The doublet `t̄_R ψ_L`, for one spinor component. -/
def topBilinear (t : ℂ) (ψ : Fin 2 → ℂ) : Fin 2 → ℂ := star t • ψ

/-- The conjugate doublet `iσ₂Φ*`. -/
def conjugateDoublet (Φ : Fin 2 → ℂ) : Fin 2 → ℂ := ![star (Φ 1), -star (Φ 0)]

/-- The entries of an SU(2) matrix are related by conjugation. -/
theorem su2_entries {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ specialUnitaryGroup (Fin 2) ℂ) :
    star (U 0 0) = U 1 1 ∧ star (U 0 1) = -U 1 0 := by
  obtain ⟨h, hdet⟩ := mem_specialUnitaryGroup_iff.mp hU
  have key : star U = U.adjugate := by
    calc star U = star U * (U * U.adjugate) := by rw [mul_adjugate, hdet, one_smul, mul_one]
      _ = U.adjugate := by rw [← mul_assoc, mem_unitaryGroup_iff'.mp h, one_mul]
  rw [adjugate_fin_two] at key
  have h₀ := congrFun (congrFun key 0) 0
  have h₁ := congrFun (congrFun key 1) 0
  simp only [star_apply, of_apply, cons_val', cons_val_zero, cons_val_one] at h₀ h₁
  exact ⟨by simpa using h₀, by simpa using h₁⟩

/-- The conjugate of a doublet is a doublet. -/
theorem conjugateDoublet_mulVec {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ specialUnitaryGroup (Fin 2) ℂ) (Φ : Fin 2 → ℂ) :
    conjugateDoublet (U *ᵥ Φ) = U *ᵥ conjugateDoublet Φ := by
  obtain ⟨h₀, h₁⟩ := su2_entries hU
  have h₂ : star (U 1 0) = -U 0 1 := by
    rw [← neg_eq_iff_eq_neg, ← star_neg, ← h₁, star_star]
  have h₃ : star (U 1 1) = U 0 0 := by rw [← h₀, star_star]
  ext i
  fin_cases i
  · simp only [conjugateDoublet, mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, cons_val_zero,
      cons_val_one, star_add, star_mul', h₂, h₃]
    ring
  · simp only [conjugateDoublet, mulVec, dotProduct, Fin.sum_univ_two, Fin.mk_one, cons_val_zero,
      cons_val_one, star_add, star_mul', h₀, h₁]
    ring

/-- **The conjugate top bilinear is a Higgs doublet.** Let the quark doublet transform with an SU(2)
matrix `U` and the phase of its hypercharge, and the right-handed top quark, a singlet, with the
phase of its own. Then `iσ₂(t̄_R ψ_L)*` transforms with `U` and with the phase of hypercharge
`+1/2`. -/
theorem conjugate_topBilinear_isHiggsDoublet {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ specialUnitaryGroup (Fin 2) ℂ) (θ : ℝ) (t : ℂ) (ψ : Fin 2 → ℂ) :
    conjugateDoublet (topBilinear (hyperchargePhase topSingletHypercharge θ * t)
        (hyperchargePhase quarkDoubletHypercharge θ • U *ᵥ ψ)) =
      hyperchargePhase (1 / 2) θ • U *ᵥ conjugateDoublet (topBilinear t ψ) := by
  have hsmul (c : ℂ) (Φ : Fin 2 → ℂ) : conjugateDoublet (c • Φ) = star c • conjugateDoublet Φ := by
    ext i
    fin_cases i <;> simp [conjugateDoublet]
  have hY : star (star (hyperchargePhase topSingletHypercharge θ) *
      hyperchargePhase quarkDoubletHypercharge θ) = hyperchargePhase (1 / 2) θ := by
    rw [star_hyperchargePhase, hyperchargePhase_mul, star_hyperchargePhase]
    congr 1
    norm_num [quarkDoubletHypercharge, topSingletHypercharge, hyperchargeOf]
  have hB : topBilinear (hyperchargePhase topSingletHypercharge θ * t)
      (hyperchargePhase quarkDoubletHypercharge θ • U *ᵥ ψ) =
      (star (hyperchargePhase topSingletHypercharge θ) *
        hyperchargePhase quarkDoubletHypercharge θ) • U *ᵥ topBilinear t ψ := by
    simp only [topBilinear, mulVec_smul, smul_smul, star_mul']
    congr 1
    ring
  rw [hB, hsmul, hY, conjugateDoublet_mulVec hU]

/-- The same law for a sum over the spinor and colour components. -/
theorem conjugate_sum_topBilinear_isHiggsDoublet {ι : Type*} (s : Finset ι)
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ specialUnitaryGroup (Fin 2) ℂ) (θ : ℝ) (t : ι → ℂ)
    (ψ : ι → Fin 2 → ℂ) :
    conjugateDoublet (∑ i ∈ s, topBilinear (hyperchargePhase topSingletHypercharge θ * t i)
        (hyperchargePhase quarkDoubletHypercharge θ • U *ᵥ ψ i)) =
      hyperchargePhase (1 / 2) θ • U *ᵥ conjugateDoublet (∑ i ∈ s, topBilinear (t i) (ψ i)) := by
  have hsum (Φ : ι → Fin 2 → ℂ) :
      conjugateDoublet (∑ i ∈ s, Φ i) = ∑ i ∈ s, conjugateDoublet (Φ i) := by
    ext a
    fin_cases a <;> simp [conjugateDoublet, Finset.sum_apply]
  rw [hsum, hsum, mulVec_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => conjugate_topBilinear_isHiggsDoublet hU θ (t i) (ψ i)

/-! ## 3. The electroweak scale in the quark-loop approximation -/

/-- The formula of Pagels and Stokar, `v² = (N_c/8π²) m_t² ln(Λ²/m_t²)`. -/
def pagelsStokarVEVSq (N_c : ℕ) (m_t Λ : ℝ) : ℝ :=
  ((N_c : ℝ) / (8 * Real.pi ^ 2)) * m_t ^ 2 * Real.log (Λ ^ 2 / m_t ^ 2)

theorem pagelsStokarVEVSq_pos
    (N_c : ℕ) (m_t Λ : ℝ) (hN : 0 < N_c) (hm : 0 < m_t) (hΛ : m_t < Λ) :
    0 < pagelsStokarVEVSq N_c m_t Λ := by
  unfold pagelsStokarVEVSq
  have hN_real : (0 : ℝ) < (N_c : ℝ) := by exact_mod_cast hN
  have hm2 : 0 < m_t ^ 2 := pow_pos hm 2
  have h_ratio : 1 < Λ ^ 2 / m_t ^ 2 := by
    rw [one_lt_div₀ hm2]
    exact pow_lt_pow_left₀ hΛ (le_of_lt hm) (by decide)
  have h_log : 0 < Real.log (Λ ^ 2 / m_t ^ 2) := Real.log_pos h_ratio
  positivity

/-- The cutoff as a function of the top mass and the electroweak scale. -/
theorem cutoffSq_of_pagelsStokar {N_c : ℕ} {m_t Λ v : ℝ} (hN : 0 < N_c) (hm : 0 < m_t) (hΛ : 0 < Λ)
    (h : pagelsStokarVEVSq N_c m_t Λ = v ^ 2) :
    Λ ^ 2 = m_t ^ 2 * Real.exp (8 * Real.pi ^ 2 * v ^ 2 / (N_c * m_t ^ 2)) := by
  have hN' : (N_c : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hlog : Real.log (Λ ^ 2 / m_t ^ 2) = 8 * Real.pi ^ 2 * v ^ 2 / (N_c * m_t ^ 2) := by
    rw [← h, pagelsStokarVEVSq]
    field_simp
  rw [← hlog, Real.exp_log (by positivity)]
  field_simp

/-- **The quark loop alone needs a large cutoff.** With three colours, `v = 246` GeV and a top mass
between 160 and 174 GeV, the cutoff is above `10¹³` GeV. -/
theorem cutoff_gt_of_top_mass {m_t Λ : ℝ} (h₁ : 160 ≤ m_t) (h₂ : m_t ≤ 174) (hΛ : 0 < Λ)
    (h : pagelsStokarVEVSq 3 m_t Λ = 246 ^ 2) : 10 ^ 13 < Λ := by
  have hm : 0 < m_t := by linarith
  have hsq := cutoffSq_of_pagelsStokar (by norm_num) hm hΛ h
  have hexp : (52 : ℝ) ≤ 8 * Real.pi ^ 2 * 246 ^ 2 / ((3 : ℕ) * m_t ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have hpi := Real.pi_gt_d2
    push_cast
    nlinarith [mul_self_nonneg (Real.pi - 3.14), mul_self_nonneg (174 - m_t)]
  have he : (27 / 10 : ℝ) ^ 52 ≤ Real.exp 52 := by
    have h1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (27 / 10 : ℝ) ^ 52 ≤ Real.exp 1 ^ 52 := by gcongr
      _ = Real.exp 52 := by rw [← Real.exp_nat_mul]; norm_num
  have hΛsq : ((10 : ℝ) ^ 13) ^ 2 < Λ ^ 2 := by
    calc ((10 : ℝ) ^ 13) ^ 2 < 160 ^ 2 * (27 / 10) ^ 52 := by norm_num
      _ ≤ m_t ^ 2 * Real.exp (8 * Real.pi ^ 2 * 246 ^ 2 / ((3 : ℕ) * m_t ^ 2)) := by
          gcongr
          exact he.trans (Real.exp_le_exp.mpr hexp)
      _ = Λ ^ 2 := hsq.symm
  exact lt_of_pow_lt_pow_left₀ 2 hΛ.le hΛsq

end SKEFTHawking.BHLGaugeEmbedding

end
