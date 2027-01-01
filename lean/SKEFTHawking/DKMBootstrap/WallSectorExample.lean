import SKEFTHawking.DKMBootstrap.SumRuleThermometer

/-!
# One free particle between Dirichlet walls

`SumRuleThermometer.wall_noise_bounds` takes a complete eigenbasis
(`WallSpectrum`) and a set of form premises (`WallFormPremises`) as inputs. This
module constructs both in the simplest case where the density is not constant:
one particle, no trap, Dirichlet walls at `0` and `L = T/2`, and the profile
`f(t) = cos(2πt/T) = cos(πt/L)`.

The Hamiltonian is the one-particle wall Hamiltonian `a (-d²/dx²)` with Dirichlet
walls. Its eigenvectors are the sine modes with energies `a (π/L)² (k+1)²`
(`sineMode_eigenvector`), and they are complete (`freeSpectrum`). Multiplying
by `f` takes a mode to half the sum of its two neighbours, so every spectral sum
over final levels has at most two terms. With `f'² = (π/L)² (1 - f²)` the kinetic
product rule becomes an identity between numbers (`freeFormPremises`). The levels
are not degenerate and `f` has no diagonal elements, so the equal-energy part of
the static response vanishes (`free_staticResponse_eq`).

The results are textbook quantum mechanics of a particle in a box. No novelty is
claimed.

The pair interaction is an arbitrary smooth even function, but it vanishes for
one particle, so this is a case without interaction. Nothing here constructs the
premises for two or more particles, a trap or Neumann walls.
-/

namespace SKEFTHawking.DKMBootstrap.WallSectorExample

noncomputable section

open BECBosonicSectors BECMicroscopicDensity BECMicroscopicPotential BECPhysicalWallModes
  BECWallParity BECResponseTail SumRuleThermometer MeasureTheory
open scoped ContDiff

/-- The density profile `cos(2πt/T)`. On the interval `(0, T/2)` it falls from `1` to `-1`. -/
def cosProfile (T t : ℝ) : ℝ := Real.cos (2 * Real.pi / T * t)

/-- The profile is smooth. -/
theorem cosProfile_smooth (T : ℝ) : ContDiff ℝ ∞ (cosProfile T) := by
  unfold cosProfile
  fun_prop

/-- The level spacing unit `a (π/L)²`, `L = T/2`. -/
def levelUnit (T a : ℝ) : ℝ := a * (Real.pi / (T / 2)) ^ 2

/-- The energies `a (π/L)² (k+1)²` of one particle between Dirichlet walls. -/
def dirichletLevel (T a : ℝ) (k : ℕ) : ℝ := levelUnit T a * ((k : ℝ) + 1) ^ 2

private theorem oddIndex_injective : Function.Injective oddIndex := fun m n h ↦ by
  have := congrArg Subtype.val h
  simpa [oddIndex] using this

private theorem oddIndex_surjective : Function.Surjective oddIndex := fun n ↦
  ⟨n.val - 1, Subtype.ext (Nat.sub_add_cancel (n.property rfl))⟩

variable (T : ℝ) [Fact (0 < T)]

/-- The sine mode with `k + 1` half waves, as a vector of the one-particle sector. -/
def sineMode (k : ℕ) : BosonicHilbert 0 (T / 2) 1 :=
  intervalBosonicUnitary 0 (T / 2) (wallMode T true (oddIndex k))

/-- The sine modes are orthonormal. -/
theorem sineMode_orthonormal : Orthonormal ℂ (sineMode T) :=
  ((wallMode_orthonormal T true).comp _ oddIndex_injective).comp_linearIsometryEquiv
    (intervalBosonicUnitary 0 (T / 2))

/-- The sine modes span a dense subspace of the one-particle sector. -/
theorem sineMode_dense :
    (Submodule.span ℂ (Set.range (sineMode T))).topologicalClosure = ⊤ := by
  let U := (intervalBosonicUnitary 0 (T / 2)).toContinuousLinearEquiv
  have hd : DenseRange U.toContinuousLinearMap := U.surjective.denseRange
  have h := hd.topologicalClosure_map_submodule (wallMode_dense T true)
  rw [Submodule.map_span, ← Set.range_comp, ← oddIndex_surjective.range_comp] at h
  exact h

/-- The sine modes as a Hilbert basis of the one-particle sector. -/
def sineBasis : HilbertBasis ℕ ℂ (BosonicHilbert 0 (T / 2) 1) :=
  HilbertBasis.mk (sineMode_orthonormal T) (sineMode_dense T).ge

/-- The basis vectors are the sine modes. -/
theorem sineBasis_apply (k : ℕ) : sineBasis T k = sineMode T k :=
  congrFun (HilbertBasis.coe_mk _ _) k

/-- Each sine mode is an eigenvector of the one-particle wall Hamiltonian without a
trap. The pair interaction `U` is arbitrary, since it vanishes for one particle. -/
theorem sineMode_eigenvector (a : ℝ) (U : ℝ → ℝ) (hU : ContDiff ℝ ∞ U)
    (hEven : Function.Even U) (k : ℕ) :
    (sineMode T k, (dirichletLevel T a k : ℂ) • sineMode T k) ∈
      (BECInteractingWallFock.hamiltonianFamily T a true (fun _ ↦ 0) U contDiff_const hU
        hEven 1).graph := by
  let n := oddIndex k
  let W := wallHamiltonian T a (sign true) (sign_sq true) (realProfile fun _ ↦ 0)
    (realProfile_smooth _ contDiff_const)
  have hm : wallMode T true n ∈ W.domain := by
    rw [wallHamiltonian_domain]
    exact wallMode_mem_domain T a true n
  have hz : intervalMultiplier T (realProfile fun _ ↦ 0) (realProfile_smooth _ contDiff_const)
      (wallMode T true n) = ((0 : ℝ) : ℂ) • wallMode T true n :=
    intervalMultiplier_const_apply T _ _
  have hact : W ⟨_, hm⟩ = (dirichletLevel T a k : ℂ) • wallMode T true n := by
    change halfKinetic T (BECPeriodicCommutator.scale T a) (sign true) (sign_sq true)
      (modeDomain T a true n) + intervalMultiplier T (realProfile fun _ ↦ 0)
        (realProfile_smooth _ contDiff_const) (wallMode T true n) = _
    rw [wallMode_action, hz, Complex.ofReal_zero, zero_smul, add_zero]
    congr 2
    simp [dirichletLevel, levelUnit, n, oddIndex]
  rw [BECInteractingWallFock.hamiltonianFamily_one]
  refine (LinearPMap.mem_graph_iff _).mpr
    ⟨⟨_, (intervalBosonicUnitary 0 (T / 2)).map_mem_unitaryConj_domain ⟨_, hm⟩⟩, rfl, ?_⟩
  refine ((intervalBosonicUnitary 0 (T / 2)).unitaryConj_map_apply' (A := W) ⟨_, hm⟩).trans ?_
  rw [hact, map_smul]
  rfl

/-- The physical sine representative of a Dirichlet mode, up to its constant phase. -/
private theorem wallMode_sin (k : ℕ) :
    (wallMode T true (oddIndex k) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo 0 (T / 2))]
      fun x ↦ ((Real.sqrt (T / 2))⁻¹ : ℂ) * ((Real.sqrt 2 : ℂ) * Complex.I) *
        (Real.sin (((k : ℝ) + 1) * (2 * Real.pi / T * x)) : ℂ) := by
  filter_upwards [wallMode_ae T true (oddIndex k)] with x hx
  rw [hx]
  have hT : (T : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : 0 < T).ne'
  have e1 : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) + 1) * x / T =
      ((((k : ℝ) + 1) * (2 * Real.pi / T * x) : ℝ) : ℂ) * Complex.I := by
    push_cast
    field_simp
  have e2 : 2 * (Real.pi : ℂ) * Complex.I * (-1 + -(k : ℂ)) * x / T =
      -((((k : ℝ) + 1) * (2 * Real.pi / T * x) : ℝ) : ℂ) * Complex.I := by
    push_cast
    field_simp
    ring
  simp only [wallRepresentative, circlePair, normalization, oddIndex, sign, Nat.succ_ne_zero,
    ite_true, ite_false, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul, AddCircle.fourier_coe_apply]
  push_cast
  rw [show -((k : ℂ) + 1) = -1 + -(k : ℂ) by ring, e1, e2, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg]
  push_cast
  ring

/-- Multiplication by the cosine on the lowest sine mode. -/
private theorem interval_cos_zero :
    intervalMultiplier T (realProfile (cosProfile T)) (realProfile_smooth _ (cosProfile_smooth T))
      (wallMode T true (oddIndex 0)) = (1 / 2 : ℂ) • wallMode T true (oddIndex 1) := by
  apply Lp.ext
  filter_upwards [intervalMultiplier_ae T (realProfile (cosProfile T))
    (realProfile_smooth _ (cosProfile_smooth T)) (wallMode T true (oddIndex 0)),
    wallMode_sin T 0, wallMode_sin T 1,
    Lp.coeFn_smul (1 / 2 : ℂ) (wallMode T true (oddIndex 1))] with x h h0 h1 hs
  rw [h, hs, Pi.smul_apply, h0, h1, smul_eq_mul, realProfile, cosProfile]
  generalize 2 * Real.pi / T * x = θ
  rw [show ((0 : ℕ) : ℝ) + 1 = 1 by norm_num, show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num, one_mul,
    Real.sin_two_mul]
  push_cast
  ring

/-- Multiplication by the cosine couples each higher sine mode to its two neighbours. -/
private theorem interval_cos_succ (k : ℕ) :
    intervalMultiplier T (realProfile (cosProfile T)) (realProfile_smooth _ (cosProfile_smooth T))
      (wallMode T true (oddIndex (k + 1))) = (1 / 2 : ℂ) •
        (wallMode T true (oddIndex k) + wallMode T true (oddIndex (k + 2))) := by
  apply Lp.ext
  filter_upwards [intervalMultiplier_ae T (realProfile (cosProfile T))
    (realProfile_smooth _ (cosProfile_smooth T)) (wallMode T true (oddIndex (k + 1))),
    wallMode_sin T k, wallMode_sin T (k + 1), wallMode_sin T (k + 2),
    Lp.coeFn_smul (1 / 2 : ℂ) (wallMode T true (oddIndex k) + wallMode T true (oddIndex (k + 2))),
    Lp.coeFn_add (wallMode T true (oddIndex k)) (wallMode T true (oddIndex (k + 2)))]
    with x h h0 h1 h2 hs ha
  rw [h, hs, Pi.smul_apply, ha, Pi.add_apply, h0, h1, h2, smul_eq_mul, realProfile, cosProfile]
  generalize 2 * Real.pi / T * x = θ
  have key : Real.sin (((k : ℝ) + 1) * θ) + Real.sin ((((k + 2 : ℕ) : ℝ) + 1) * θ) =
      2 * (Real.cos θ * Real.sin ((((k + 1 : ℕ) : ℝ) + 1) * θ)) := by
    push_cast
    rw [show ((k : ℝ) + 1) * θ = (k + 1 + 1) * θ - θ by ring,
      show ((k : ℝ) + 2 + 1) * θ = (k + 1 + 1) * θ + θ by ring, Real.sin_sub, Real.sin_add]
    ring
  have key' := congrArg (fun r : ℝ ↦ (r : ℂ)) key
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat] at key' ⊢
  linear_combination (-(1 / 2) * ((Real.sqrt (T / 2))⁻¹ : ℂ) *
    ((Real.sqrt 2 : ℂ) * Complex.I)) * key'

/-- The density operator of the profile. -/
private abbrev density : BosonicHilbert 0 (T / 2) 1 →L[ℂ] BosonicHilbert 0 (T / 2) 1 :=
  wallDensity T 1 (cosProfile T) (cosProfile_smooth T)

/-- The density takes the lowest mode to half the next one. -/
theorem density_sineMode_zero :
    wallDensity T 1 (cosProfile T) (cosProfile_smooth T) (sineMode T 0) =
      (1 / 2 : ℂ) • sineMode T 1 := by
  refine (sectorDensity_one_intervalUnitary T _ _ _).trans ?_
  rw [interval_cos_zero, map_smul]
  rfl

/-- The density takes every higher mode to half the sum of its two neighbours. -/
theorem density_sineMode_succ (k : ℕ) :
    wallDensity T 1 (cosProfile T) (cosProfile_smooth T) (sineMode T (k + 1)) =
      (1 / 2 : ℂ) • (sineMode T k + sineMode T (k + 2)) := by
  refine (sectorDensity_one_intervalUnitary T _ _ _).trans ?_
  rw [interval_cos_succ, map_smul, map_add]
  rfl

omit [Fact (0 < T)] in
private theorem inner_half (u v : BosonicHilbert 0 (T / 2) 1) :
    inner ℂ u ((1 / 2 : ℂ) • v) = 1 / 2 * inner ℂ u v := inner_smul_right u v _

private theorem intensity_zero (k : ℕ) :
    intensity (sineBasis T) (density T) 0 k = if k = 1 then 1 / 4 else 0 := by
  rw [intensity, sineBasis_apply, sineBasis_apply, density_sineMode_zero, inner_half,
    orthonormal_iff_ite.mp (sineMode_orthonormal T)]
  split_ifs <;> norm_num

private theorem intensity_succ (j k : ℕ) :
    intensity (sineBasis T) (density T) (j + 1) k =
      (if k = j then 1 / 4 else 0) + if k = j + 2 then 1 / 4 else 0 := by
  rw [intensity, sineBasis_apply, sineBasis_apply, density_sineMode_succ, inner_half,
    inner_add_right, orthonormal_iff_ite.mp (sineMode_orthonormal T),
    orthonormal_iff_ite.mp (sineMode_orthonormal T)]
  by_cases h1 : k = j
  · subst h1
    norm_num
  · by_cases h2 : k = j + 2 <;> norm_num [h1, h2]

/-- Weighted row sums of the intensities: only the neighbouring modes contribute. -/
private theorem row_hasSum (g : ℕ → ℝ) (j : ℕ) :
    HasSum (fun k ↦ g k * intensity (sineBasis T) (density T) j k)
      (((if j = 0 then 0 else g (j - 1)) + g (j + 1)) / 4) := by
  cases j with
  | zero =>
    have h := hasSum_ite_eq (1 : ℕ) (g 1 / 4)
    simp only [intensity_zero, ite_true, zero_add]
    refine h.congr_fun fun k ↦ ?_
    by_cases hk : k = 1
    · subst hk
      simp only [ite_true]
      ring
    · simp only [hk, ite_false, mul_zero]
  | succ j =>
    have h := (hasSum_ite_eq j (g j / 4)).add (hasSum_ite_eq (j + 2) (g (j + 2) / 4))
    simp only [intensity_succ, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, add_div]
    refine h.congr_fun fun k ↦ ?_
    by_cases h1 : k = j
    · subst h1
      simp only [ite_true, Nat.left_eq_add, OfNat.ofNat_ne_zero, ite_false, add_zero]
      ring
    · by_cases h2 : k = j + 2
      · subst h2
        simp only [h1, ite_true, ite_false, zero_add]
        ring
      · simp only [h1, h2, ite_false, add_zero, mul_zero]

/-- The squared norm of the density applied to a mode. -/
private theorem norm_density (j : ℕ) :
    ‖density T (sineBasis T j)‖ ^ 2 = if j = 0 then 1 / 4 else 1 / 2 := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) ((sineBasis T).repr (density T (sineBasis T j)))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, (sineBasis T).repr.norm_map,
    (sineBasis T).repr_apply_apply] at h
  have h' := row_hasSum T (fun _ ↦ 1) j
  simp only [one_mul] at h'
  rw [h.unique h']
  split_ifs <;> norm_num

omit [Fact (0 < T)] in
private theorem deriv_cosProfile (t : ℝ) :
    deriv (cosProfile T) t ^ 2 = (2 * Real.pi / T) ^ 2 * (1 - cosProfile T t ^ 2) := by
  have h : HasDerivAt (cosProfile T) (-Real.sin (2 * Real.pi / T * t) * (2 * Real.pi / T)) t := by
    have := ((hasDerivAt_id t).const_mul (2 * Real.pi / T)).cos
    rw [mul_one] at this
    exact this
  rw [h.deriv, cosProfile, ← Real.sin_sq]
  ring

omit [Fact (0 < T)] in
/-- For this profile `f'² = (2π/T)² (1 - f²)`, so the thermal gradient weight of a unit
vector is fixed by the norm of the density applied to it. -/
private theorem gradient_eq (ψ : BosonicHilbert 0 (T / 2) 1) (hψ : ‖ψ‖ = 1) :
    gradientExpectation T 1 (cosProfile T) (cosProfile_smooth T) ψ =
      (2 * Real.pi / T) ^ 2 * (1 - ‖density T ψ‖ ^ 2) := by
  let F := density T
  have hsq : ContDiff ℝ ∞ (fun s ↦ deriv (cosProfile T) s ^ 2) := by
    have h : ContDiff ℝ (∞ + 1) (cosProfile T) := by simpa using cosProfile_smooth T
    exact h.deriv'.pow 2
  have hop : wallDensity T 1 (fun s ↦ deriv (cosProfile T) s ^ 2) hsq ψ =
      (((2 * Real.pi / T) ^ 2 : ℝ) : ℂ) • (ψ - F (F ψ)) := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [sectorDensity_ae 0 (T / 2) 1 _ (realProfile_smooth _ hsq) ψ,
      sectorDensity_ae 0 (T / 2) 1 _ (realProfile_smooth _ (cosProfile_smooth T)) (F ψ),
      sectorDensity_ae 0 (T / 2) 1 _ (realProfile_smooth _ (cosProfile_smooth T)) ψ,
      Lp.coeFn_smul (((2 * Real.pi / T) ^ 2 : ℝ) : ℂ)
        ((ψ : ConfigurationHilbert 0 (T / 2) 1) - (F (F ψ) : ConfigurationHilbert 0 (T / 2) 1)),
      Lp.coeFn_sub (ψ : ConfigurationHilbert 0 (T / 2) 1)
        (F (F ψ) : ConfigurationHilbert 0 (T / 2) 1)] with x h1 h2 h3 hs hd
    refine h1.trans (Eq.trans ?_ hs.symm)
    rw [Pi.smul_apply, hd, Pi.sub_apply]
    change _ = _ • ((ψ : ConfigurationHilbert 0 (T / 2) 1) x - (sectorDensity 0 (T / 2) 1
      (realProfile (cosProfile T)) (realProfile_smooth _ (cosProfile_smooth T)) (F ψ) :
        ConfigurationHilbert 0 (T / 2) 1) x)
    rw [h2]
    change _ = _ • ((ψ : ConfigurationHilbert 0 (T / 2) 1) x - _ * (sectorDensity 0 (T / 2) 1
      (realProfile (cosProfile T)) (realProfile_smooth _ (cosProfile_smooth T)) ψ :
        ConfigurationHilbert 0 (T / 2) 1) x)
    rw [h3, densitySymbol_one, densitySymbol_one, realProfile, realProfile, deriv_cosProfile,
      smul_eq_mul]
    push_cast
    ring
  have hsymm : inner ℂ ψ (F (F ψ)) = inner ℂ (F ψ) (F ψ) := by
    have h := sectorPotential_symmetric 0 (T / 2) 1 (cosProfile T) (fun _ ↦ 0) (cosProfile_smooth T)
      contDiff_const ψ (F ψ)
    change inner ℂ (sectorPotential 0 (T / 2) 1 (cosProfile T) (fun _ ↦ 0) _ _ ψ) (F ψ) =
      inner ℂ ψ (sectorPotential 0 (T / 2) 1 (cosProfile T) (fun _ ↦ 0) _ _ (F ψ)) at h
    rw [sectorPotential_no_pair, sectorPotential_no_pair] at h
    exact h.symm
  have hscale (v : BosonicHilbert 0 (T / 2) 1) (c : ℂ) :
      inner ℂ ψ (c • v) = c * inner ℂ ψ v := inner_smul_right ψ v c
  rw [gradientExpectation, hop, hscale, inner_sub_right, hsymm, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K, hψ, Complex.re_ofReal_mul]
  congr 1
  norm_cast

private theorem levelUnit_pos {a : ℝ} (ha : 0 < a) : 0 < levelUnit T a := by
  have : 0 < T := Fact.out
  unfold levelUnit
  positivity

omit [Fact (0 < T)] in
private theorem level_eq (a : ℝ) : a * (2 * Real.pi / T) ^ 2 = levelUnit T a := by
  unfold levelUnit
  congr 2
  ring

private theorem summable_level_pow {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (n : ℕ) :
    Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ n * boltzmann (dirichletLevel T a) β k := by
  have hc : 0 < β * levelUnit T a := mul_pos hβ (levelUnit_pos T ha)
  have h := (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul n hc)
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity) (Real.exp_pos _).le)
    (fun k ↦ ?_) h
  push_cast
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h1 : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have := mul_le_mul_of_nonneg_left h1 hc.le
  unfold dirichletLevel
  linarith

/-- The complete Dirichlet spectrum of one particle without a trap, for any smooth even
pair interaction. -/
def freeSpectrum (a : ℝ) (U : ℝ → ℝ) (hU : ContDiff ℝ ∞ U) (hEven : Function.Even U) :
    WallSpectrum T 1 a true (fun _ ↦ 0) U contDiff_const hU hEven ℕ where
  basis := sineBasis T
  energy := dirichletLevel T a
  eigenvector j := by
    rw [sineBasis_apply]
    exact sineMode_eigenvector T a U hU hEven j

/-- All form premises hold for this spectrum and the cosine profile, with shift zero. -/
def freeFormPremises {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (U : ℝ → ℝ) (hU : ContDiff ℝ ∞ U)
    (hEven : Function.Even U) :
    WallFormPremises (freeSpectrum T a U hU hEven) β (cosProfile T) (cosProfile_smooth T) where
  shift := 0
  shiftedEnergy_nonneg j := by
    have := levelUnit_pos T ha
    change 0 ≤ dirichletLevel T a j + 0
    unfold dirichletLevel
    positivity
  heatTrace := (summable_level_pow T ha hβ 0).congr fun k ↦ by
    rw [pow_zero, one_mul]
    rfl
  firstEnergy := by
    refine ((summable_level_pow T ha hβ 2).mul_left (levelUnit T a)).congr fun k ↦ ?_
    change _ = boltzmann (dirichletLevel T a) β k * (dirichletLevel T a k + 0)
    rw [dirichletLevel]
    ring
  shiftedForm j :=
    ((if j = 0 then 0 else dirichletLevel T a (j - 1)) + dirichletLevel T a (j + 1)) / 4
  spectralFormExpansion j := by
    refine (row_hasSum T (dirichletLevel T a) j).congr_fun fun k ↦ ?_
    change (dirichletLevel T a k + 0) * _ = _
    rw [add_zero]
    rfl
  productRule j := by
    change _ - (dirichletLevel T a j + 0) * ‖density T (sineBasis T j)‖ ^ 2 =
      a * gradientExpectation T 1 (cosProfile T) (cosProfile_smooth T) (sineBasis T j)
    rw [gradient_eq T _ ((sineBasis T).orthonormal.norm_eq_one j), ← mul_assoc, level_eq,
      norm_density]
    cases j with
    | zero =>
      simp only [dirichletLevel, ite_true, Nat.cast_zero, zero_add]
      push_cast
      ring
    | succ j =>
      simp only [dirichletLevel, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      push_cast
      ring

/-- A population-weighted sum of a quantity that differs in the lowest level only. -/
private theorem weighted_sum {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (x y : ℝ) :
    ∑' j, gibbsProbability (dirichletLevel T a) β j * (if j = 0 then x else y) =
      y + gibbsProbability (dirichletLevel T a) β 0 * (x - y) := by
  have hZ : Summable (boltzmann (dirichletLevel T a) β) :=
    (summable_level_pow T ha hβ 0).congr fun k ↦ by rw [pow_zero, one_mul]
  have hp := gibbs_probability_sum (dirichletLevel T a) β hZ
  have h := ((hp.2 ▸ hp.1.hasSum).mul_right y).add
    (hasSum_ite_eq (0 : ℕ) (gibbsProbability (dirichletLevel T a) β 0 * (x - y)))
  rw [one_mul] at h
  rw [← h.tsum_eq]
  refine tsum_congr fun j ↦ ?_
  by_cases hj : j = 0
  · subst hj
    simp only [ite_true]
    ring
  · simp only [ite_eq_right hj, add_zero]

/-- The density has no diagonal matrix elements between sine modes. -/
private theorem intensity_self (j : ℕ) : intensity (sineBasis T) (density T) j j = 0 := by
  cases j with
  | zero => simp [intensity_zero]
  | succ j => simp [intensity_succ]

/-- The mean density vanishes in every sine mode. -/
private theorem wallDiagonal_eq_zero (j : ℕ) :
    wallDiagonal (sineBasis T) (cosProfile T) (cosProfile_smooth T) j = 0 := by
  rw [wallDiagonal, norm_eq_zero.1 (sq_eq_zero_iff.1 (intensity_self T j)), Complex.zero_re]

/-- The Dirichlet levels are not degenerate. -/
theorem dirichletLevel_injective {a : ℝ} (ha : 0 < a) :
    Function.Injective (dirichletLevel T a) := fun j k h ↦ by
  have h1 := mul_left_cancel₀ (levelUnit_pos T ha).ne' h
  have h2 := (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 h1
  exact_mod_cast add_right_cancel h2

/-- The equal-energy part of the response vanishes for one free particle: the levels are not
degenerate and the density has no diagonal elements. So the static response is the response from
pairs of different energy. -/
theorem free_staticResponse_eq {a : ℝ} (ha : 0 < a) (β : ℝ) :
    staticResponse (dirichletLevel T a) β
        (intensity (sineBasis T) (wallDensity T 1 (cosProfile T) (cosProfile_smooth T)))
        (wallDiagonal (sineBasis T) (cosProfile T) (cosProfile_smooth T)) =
      crossResponse (dirichletLevel T a) β
        (intensity (sineBasis T) (wallDensity T 1 (cosProfile T) (cosProfile_smooth T))) := by
  have h (i : ℕ × ℕ) : (if dirichletLevel T a i.1 = dirichletLevel T a i.2 then
      gibbsProbability (dirichletLevel T a) β i.1 *
        intensity (sineBasis T) (density T) i.1 i.2 else 0) = 0 := by
    split_ifs with hi
    · rw [← dirichletLevel_injective T ha hi, intensity_self, mul_zero]
    · rfl
  rw [staticResponse, equalEnergyNoise, thermalMean]
  simp only [h, wallDiagonal_eq_zero, mul_zero, tsum_zero]
  ring

/-- **The noise of one free particle.** The thermal variance of the density `cos(2πt/T)` between
Dirichlet walls is `1/2 - p₀/4`, where `p₀` is the population of the lowest level. The mean density
is zero in every level. -/
theorem free_noise_eq {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    (∑' j, gibbsProbability (dirichletLevel T a) β j *
        ‖wallDensity T 1 (cosProfile T) (cosProfile_smooth T) (sineBasis T j)‖ ^ 2) -
      (∑' j, gibbsProbability (dirichletLevel T a) β j *
        wallDiagonal (sineBasis T) (cosProfile T) (cosProfile_smooth T) j) ^ 2 =
      1 / 2 - gibbsProbability (dirichletLevel T a) β 0 / 4 := by
  simp only [norm_density, wallDiagonal_eq_zero, mul_zero, tsum_zero]
  rw [weighted_sum T ha hβ]
  ring

/-- **The paired first moment of one free particle.** Twice the kinetic constant times the thermal
mean of `f'²`, for `f = cos(2πt/T)`, is `u (1 + p₀/2)`, where `u` is `levelUnit` and `p₀` is the
population of the lowest level. -/
theorem free_moment_eq {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    2 * a * (∑' j, gibbsProbability (dirichletLevel T a) β j *
      gradientExpectation T 1 (cosProfile T) (cosProfile_smooth T) (sineBasis T j)) =
        levelUnit T a * (1 + gibbsProbability (dirichletLevel T a) β 0 / 2) := by
  have hg (j : ℕ) :
      gradientExpectation T 1 (cosProfile T) (cosProfile_smooth T) (sineBasis T j) =
        (2 * Real.pi / T) ^ 2 * (if j = 0 then 3 / 4 else 1 / 2) := by
    rw [gradient_eq T _ ((sineBasis T).orthonormal.norm_eq_one j), norm_density]
    split_ifs <;> norm_num
  simp only [hg, mul_left_comm _ ((2 * Real.pi / T) ^ 2), tsum_mul_left]
  rw [weighted_sum T ha hβ, ← level_eq]
  ring

/-- The wall bounds for one free particle, with every premise constructed. The
Hamiltonian is the one-particle wall Hamiltonian `a (-d²/dx²)` of
`sineMode_eigenvector`, with no trap and Dirichlet walls at `0` and `T/2`. Its
complete spectrum is `freeSpectrum`.

Here `p₀` is the population of the lowest level, `u = a (π/L)²` is `levelUnit`
and `χ` is the static response. The noise is `1/2 - p₀/4` (`free_noise_eq`) and
the paired first moment is `u (1 + p₀/2)` (`free_moment_eq`). The density
connects neighbouring levels, so `χ` is positive, and some density
transition has energy at most `√(u (1 + p₀/2) / χ)`.
The equal-energy part of `χ` vanishes (`free_staticResponse_eq`), so the
unequal-energy response of `wall_noise_bounds` is the same number. -/
theorem free_particle_noise_bounds {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    let F := wallDensity T 1 (cosProfile T) (cosProfile_smooth T)
    let p₀ := gibbsProbability (dirichletLevel T a) β 0
    let χ := staticResponse (dirichletLevel T a) β (intensity (sineBasis T) F)
      (wallDiagonal (sineBasis T) (cosProfile T) (cosProfile_smooth T))
    0 < χ ∧ χ / β ≤ 1 / 2 - p₀ / 4 ∧
      1 / 2 - p₀ / 4 ≤ χ / 2 * noiseKernel β √(levelUnit T a * (1 + p₀ / 2) / χ) ∧
      ∃ j k, dirichletLevel T a j < dirichletLevel T a k ∧ 0 < intensity (sineBasis T) F j k ∧
        dirichletLevel T a k - dirichletLevel T a j ≤ √(levelUnit T a * (1 + p₀ / 2) / χ) := by
  intro F p₀ χ
  let U : ℝ → ℝ := fun _ ↦ 0
  have hU : ContDiff ℝ ∞ U := contDiff_const
  have hEven : Function.Even U := fun _ ↦ rfl
  let spec := freeSpectrum T a U hU hEven
  let prem := freeFormPremises T ha hβ U hU hEven
  have hu := levelUnit_pos T ha
  have heq : χ = crossResponse (dirichletLevel T a) β (intensity (sineBasis T) F) :=
    free_staticResponse_eq T ha β
  have hχ : 0 < χ := heq ▸ (wall_crossResponse_pos_iff spec hβ ha.le prem).1.2 ⟨0, 1, by
    change dirichletLevel T a 0 < dirichletLevel T a 1
    unfold dirichletLevel
    norm_num
    linarith, by
    change 0 < intensity (sineBasis T) (density T) 0 1
    rw [intensity_zero]
    norm_num⟩
  obtain ⟨C, hC⟩ : ∃ C, ∀ t ∈ Set.Icc 0 (T / 2), |deriv (cosProfile T) t| ≤ C :=
    isCompact_Icc.exists_bound_of_continuousOn
      ((cosProfile_smooth T).continuous_deriv (by simp)).continuousOn
  obtain ⟨hM, hlow, hup, -, hex⟩ := wall_noise_bounds spec hβ ha.le prem hC
  have hS : (∑' j, gibbsProbability spec.energy β j * ‖F (spec.basis j)‖ ^ 2) -
      (∑' j, gibbsProbability spec.energy β j *
        wallDiagonal spec.basis (cosProfile T) (cosProfile_smooth T) j) ^ 2 = 1 / 2 - p₀ / 4 :=
    free_noise_eq T ha hβ
  have hM' : 2 * a * (∑' j, gibbsProbability spec.energy β j *
      gradientExpectation T 1 (cosProfile T) (cosProfile_smooth T) (spec.basis j)) =
        levelUnit T a * (1 + p₀ / 2) := free_moment_eq T ha hβ
  rw [hS] at hlow hup
  rw [hM, hM'] at hup hex
  refine ⟨hχ, hlow, hup, ?_⟩
  rw [heq]
  exact (hex (heq ▸ hχ)).1

end

end SKEFTHawking.DKMBootstrap.WallSectorExample
