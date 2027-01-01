import Mathlib
import SKEFTHawking.SpinWuDatumClosed
import SKEFTHawking.CharacteristicSquareModEight
import SKEFTHawking.LatticeSignatureCongr
import SKEFTHawking.UnitVectorSplit
import SKEFTHawking.SphereProdGramPinRetire
import SKEFTHawking.SphereProdHFourMod2Detect
import SKEFTHawking.SphereProdSpinElement
import SKEFTHawking.IntOrientationFreeTopHomology

/-!
# Characteristic squares on closed oriented four-manifolds and the period of `θ`

An integral class `c ∈ H²(M; ℤ)` that lifts the second Wu class has a characteristic
coordinate vector, so `c · c ≡ σ (mod 8)` by the van der Blij congruence
`characteristicSquareModEight_latticeSig`. The integer `N = (c · c - σ) / 8` takes the value
`1`, on lattices and already on the manifold `S² × S²`, and `exp (i θ N)` therefore has period
exactly `2 π` in `θ`.
References: F. van der Blij, "An invariant of quadratic forms mod 8", Indag. Math. 21
(Proc. KNAW A 62) (1959) 291-293, and E. Witten, arXiv:1508.04715.
No novelty is claimed.

What is data here: a finite `ℤ`-basis of `H²(M; ℤ)` (so this group has no torsion), a class `c`
reducing to the Wu class, and unimodularity of the intersection matrix in that basis. The
last one is a hypothesis because the orientations of the library need not be primitive, see
`IntOrientationScaling`; `eight_dvd_square_sub_sig_of_intPD` assumes integral Poincaré duality
instead. For `S² × S²` all three are supplied by proofs. The identification of
`N` with an analytic index is not used and not proved, so `N` is called an integer throughout.
-/

namespace SKEFTHawking.CharacteristicSquareManifold

open Matrix
open SKEFTHawking.SingularCohomologyInt
open SKEFTHawking.PoincareDualityWu (PoincareDual4Mid wuClass2 wu_relation)
open SKEFTHawking.SingularHomologyInt
open SKEFTHawking.SingularPD4Instances
open SKEFTHawking.PoincareDualityConstruct
open SKEFTHawking.SpinWuDatumClosed (eval_redCompat_of_intOrientation)

/-! ## Lifts of the Wu class -/

section Space

variable {X : TopCat}

/-- Coordinate vector of an integral class in a basis of `H²(X; ℤ)`. -/
noncomputable def coords (B : IntH2Basis X) (c : Cohomology X 2) : Fin B.rank → ℤ :=
  fun i ↦ B.basis.repr c i

private theorem sum_coords (B : IntH2Basis X) (c : Cohomology X 2) :
    ∑ i, coords B c i • B.basis i = c := B.basis.sum_repr c

/-- The matrix self-pairing of the coordinates is the intersection number `c · c`. -/
theorem selfPairing_coords (fc : IntFundamentalClass X) (B : IntH2Basis X)
    (c : Cohomology X 2) :
    selfPairing (interMatrix fc B) (coords B c) = interFormInt fc c c := by
  conv_rhs => rw [← sum_coords B c]
  simp only [selfPairing, interMatrix, of_apply, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- If `c` reduces modulo two to the Wu class, then `a · c ≡ a · a (mod 2)` for all integral
classes `a`. -/
theorem interFormInt_wu_lift (fc : IntFundamentalClass X) (P : PoincareDual4Mid X)
    (hcompat : ∀ ω : Cohomology X 4, ((fc.eval ω : ℤ) : ZMod 2) = P.mu (redH X 4 ω))
    {c : Cohomology X 2} (hc : redH X 2 c = wuClass2 P) (a : Cohomology X 2) :
    interFormInt fc a c ≡ interFormInt fc a a [ZMOD 2] := by
  have h : ((interFormInt fc a c : ℤ) : ZMod 2) = ((interFormInt fc a a : ℤ) : ZMod 2) := by
    rw [interFormInt_symm fc a c, interFormInt_apply, interFormInt_apply, hcompat, hcompat,
      redH_cupH24, redH_cupH24, hc, wu_relation,
      SKEFTHawking.SingularCohomologyMod2.cupSquare2_apply]
  exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ 2).mp h

/-- The coordinate vector of an integral lift of the Wu class is characteristic for the
intersection matrix. The evenness theorem for spin manifolds,
`SpinWuDatumClosed.interMatrix_even_of_closed`, is the case `c = 0`. -/
theorem isCharacteristic_of_wu_lift (fc : IntFundamentalClass X) (P : PoincareDual4Mid X)
    (hcompat : ∀ ω : Cohomology X 4, ((fc.eval ω : ℤ) : ZMod 2) = P.mu (redH X 4 ω))
    (B : IntH2Basis X) {c : Cohomology X 2} (hc : redH X 2 c = wuClass2 P) :
    IsCharacteristic (interMatrix fc B) (coords B c) := by
  intro i
  have h := interFormInt_wu_lift fc P hcompat hc (B.basis i)
  have e : ∑ j, interMatrix fc B i j * coords B c j = interFormInt fc (B.basis i) c := by
    conv_rhs => rw [← sum_coords B c]
    simp only [interMatrix, of_apply, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [e]
  exact h

/-- `8 ∣ c · c - σ` for an integral lift `c` of the Wu class, when the intersection matrix is
unimodular. -/
theorem eight_dvd_square_sub_sig (fc : IntFundamentalClass X) (P : PoincareDual4Mid X)
    (hcompat : ∀ ω : Cohomology X 4, ((fc.eval ω : ℤ) : ZMod 2) = P.mu (redH X 4 ω))
    (B : IntH2Basis X) (huni : IsUnimodular (interMatrix fc B))
    {c : Cohomology X 2} (hc : redH X 2 c = wuClass2 P) :
    8 ∣ interFormInt fc c c - latticeSig (interMatrix fc B) := by
  rw [← selfPairing_coords fc B c]
  exact Int.ModEq.dvd
    (characteristicSquareModEight_latticeSig _ (interMatrix_transpose fc B) huni _
      (isCharacteristic_of_wu_lift fc P hcompat B hc)).symm

end Space

section Closed

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- On a closed oriented four-manifold with torsion-free `H²`, unimodular intersection matrix
and an integral lift `c` of the Wu class, `c · c ≡ σ (mod 8)`. The duality datum and the
compatibility of the two fundamental classes are theorems of the library here. -/
theorem eight_dvd_square_sub_sig_of_closed (o : IntOrientation M)
    (B : IntH2Basis (TopCat.of M))
    (huni : IsUnimodular (interMatrix (intFundamentalClassOfIntOrientation o) B))
    {c : Cohomology (TopCat.of M) 2}
    (hc : redH (TopCat.of M) 2 c = wuClass2 (poincareDual4Mid_of_closed (M := M))) :
    8 ∣ interFormInt (intFundamentalClassOfIntOrientation o) c c -
      latticeSig (interMatrix (intFundamentalClassOfIntOrientation o) B) :=
  eight_dvd_square_sub_sig _ (poincareDual4Mid_of_closed (M := M))
    (fun ω ↦ eval_redCompat_of_intOrientation o ω) B huni hc

/-- The congruence of `eight_dvd_square_sub_sig_of_closed` with integral Poincaré duality in
place of unimodularity: duality makes the intersection matrix unimodular in every basis. -/
theorem eight_dvd_square_sub_sig_of_intPD (o : IntOrientation M)
    (B : IntH2Basis (TopCat.of M))
    (PD : IntPoincareDuality (intFundamentalClassOfIntOrientation o))
    {c : Cohomology (TopCat.of M) 2}
    (hc : redH (TopCat.of M) 2 c = wuClass2 (poincareDual4Mid_of_closed (M := M))) :
    8 ∣ interFormInt (intFundamentalClassOfIntOrientation o) c c -
      latticeSig (interMatrix (intFundamentalClassOfIntOrientation o) B) :=
  eight_dvd_square_sub_sig_of_closed o B (interMatrix_isUnimodular_of_intPD _ B PD) hc

/-- The integers `N = (c · c - σ) / 8` of the integral lifts `c` of the Wu class of `M`. -/
def wuIntegers (o : IntOrientation M) (B : IntH2Basis (TopCat.of M)) : Set ℤ :=
  {N | ∃ c : Cohomology (TopCat.of M) 2,
    redH (TopCat.of M) 2 c = wuClass2 (poincareDual4Mid_of_closed (M := M)) ∧
    interFormInt (intFundamentalClassOfIntOrientation o) c c -
      latticeSig (interMatrix (intFundamentalClassOfIntOrientation o) B) = 8 * N}

end Closed

/-! ## The manifold `S² × S²` -/

section SphereProduct

open SKEFTHawking.SpinSigmaRoute (SphereProd)
open SKEFTHawking.SphereProdHFourInt (sphereProdFundClassInt)
open SKEFTHawking.SphereWitnessTowerInt (sphereProdIntH2Basis)
open SKEFTHawking.SphereProdCrossInt (alphaOf betaOf)
open SKEFTHawking.SphereProdCrossWitnessInt (xS)

attribute [local instance] SKEFTHawking.SpinSigmaRoute.chartR4
attribute [local instance] SKEFTHawking.SphereProdSpinElement.chartR4'

/-- The product orientation class of `S² × S²` as an integral orientation: its reduction modulo
two is nonzero, hence it is the fundamental class modulo two. -/
noncomputable def sphereProdOrientation : IntOrientation SphereProd where
  fundClass := sphereProdFundClassInt
  redCompat := by
    refine SKEFTHawking.IntOrientationFreeTopHomology.eq_fundamentalClass_of_ne_zero
      (m := 2) (M := SphereProd) ?_
    intro h
    have h₁ : LinearMap.toSpanSingleton (ZMod 2) _ SphereProdHFourMod2Detect.gen4 1 =
        LinearMap.toSpanSingleton (ZMod 2) _ SphereProdHFourMod2Detect.gen4 0 := by
      rw [LinearMap.toSpanSingleton_apply, map_zero, one_smul]
      exact h
    exact one_ne_zero (SphereProdHFourMod2Detect.toSpanSingleton_gen4_bijective.1 h₁)

/-- On `S² × S²` all hypotheses of `eight_dvd_square_sub_sig_of_closed` hold, and every integer
occurs as `N = (c · c - σ) / 8` for an integral lift `c` of the Wu class. -/
theorem sphereProd_wuIntegers :
    IsUnimodular (interMatrix (intFundamentalClassOfIntOrientation sphereProdOrientation)
      sphereProdIntH2Basis) ∧
    wuIntegers sphereProdOrientation sphereProdIntH2Basis = Set.univ := by
  refine ⟨SphereProdGramPinRetire.sphereProd_s2s2_evenUnimodular'.2.1, ?_⟩
  refine Set.eq_univ_of_forall fun N ↦ ?_
  have hσ : latticeSig (interMatrix (intFundamentalClassOfIntOrientation sphereProdOrientation)
      sphereProdIntH2Basis) = 0 := SphereProdGramPinRetire.sphereProd_s2s2_latticeSig'
  set f := interFormInt (intFundamentalClassOfIntOrientation sphereProdOrientation) with hf
  have hα : f (alphaOf xS) (alphaOf xS) = 0 :=
    SphereProdGramInt.interFormInt_honest_fst_eq_zero xS xS
  have hβ : f (betaOf xS) (betaOf xS) = 0 :=
    SphereProdGramInt.interFormInt_honest_snd_eq_zero xS xS
  have hs : f (betaOf xS) (alphaOf xS) = f (alphaOf xS) (betaOf xS) := interFormInt_symm _ _ _
  have hε : f (alphaOf xS) (betaOf xS) * f (alphaOf xS) (betaOf xS) = 1 := by
    have hu : IsUnit (f (alphaOf xS) (betaOf xS)) := SphereProdHemiUnitInt.hcross_pm
    exact Int.isUnit_mul_self hu
  refine ⟨(2 : ℤ) • ((N * f (alphaOf xS) (betaOf xS)) • alphaOf xS + betaOf xS), ?_, ?_⟩
  · rw [SphereProdSpinElement.sphereProd_wuClass2_eq_zero, map_smul, ← Int.cast_smul_eq_zsmul
      (ZMod 2)]
    have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
    rw [h2, zero_smul]
  · rw [hσ]
    change f _ _ - 0 = _
    simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
      hα, hβ, hs]
    linear_combination (8 * N) * hε

end SphereProduct

/-! ## The integer `N` on lattices -/

/-- `N` is the integer `(c · c - σ) / 8` of a characteristic vector `c` of the symmetric
unimodular form `M`. -/
def IsCharInteger {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (N : ℤ) : Prop :=
  ∃ c, IsCharacteristic M c ∧ selfPairing M c - latticeSig M = 8 * N

/-- Every characteristic vector of a symmetric unimodular form has such an integer. -/
theorem exists_eq_eight_mul_of_isCharacteristic {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} (hs : Mᵀ = M)
    (hu : IsUnimodular M) {c : Fin n → ℤ} (hc : IsCharacteristic M c) :
    ∃ N, selfPairing M c - latticeSig M = 8 * N :=
  Int.ModEq.dvd (characteristicSquareModEight_latticeSig M hs hu c hc).symm

/-- On the form `(1)` of the complex projective plane the characteristic vectors are the odd
integers `2 k + 1`, with `N = k (k + 1) / 2`. -/
theorem projectivePlane_charInteger (N : ℤ) :
    IsCharInteger !![1] N ↔ ∃ k : ℤ, 2 * N = k * (k + 1) := by
  unfold IsCharInteger
  rw [latticeSig_unitBlock_one]
  constructor
  · rintro ⟨c, hc, h⟩
    have h₀ := hc 0
    simp [selfPairing] at h₀ h
    obtain ⟨k, hk⟩ : ∃ k, c 0 = 2 * k + 1 := ⟨c 0 / 2, by omega⟩
    refine ⟨k, ?_⟩
    rw [hk] at h
    linarith [show (2 * k + 1) * (2 * k + 1) - 1 = 4 * (k * (k + 1)) by ring]
  · rintro ⟨k, hk⟩
    refine ⟨fun _ ↦ 2 * k + 1, ?_, ?_⟩
    · intro i
      fin_cases i
      simp
    · simp [selfPairing]
      linear_combination (-4) * hk

/-- On the form `(1)`, the vector `c = 1` has `N = 0` and `c = 3` has `N = 1`. -/
theorem projectivePlane_values :
    IsCharacteristic !![1] ![1] ∧ selfPairing !![1] ![1] - latticeSig !![1] = 8 * 0 ∧
      IsCharacteristic !![1] ![3] ∧ selfPairing !![1] ![3] - latticeSig !![1] = 8 * 1 := by
  rw [latticeSig_unitBlock_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i; simp
  · simp [selfPairing]
  · intro i; fin_cases i; simp
  · simp [selfPairing]

/-- On the hyperbolic plane, the form of `S² × S²`, the characteristic vectors are the
`(2 a, 2 b)`. -/
theorem hyperbolic_isCharacteristic_iff (c : Fin 2 → ℤ) :
    IsCharacteristic Hyp c ↔ ∃ a b : ℤ, c = ![2 * a, 2 * b] := by
  constructor
  · intro hc
    have h₀ := hc 0
    have h₁ := hc 1
    simp [Hyp, Fin.sum_univ_two] at h₀ h₁
    refine ⟨c 0 / 2, c 1 / 2, ?_⟩
    ext i
    fin_cases i <;> simp <;> omega
  · rintro ⟨a, b, rfl⟩ i
    fin_cases i <;> simp [Hyp, Fin.sum_univ_two]

/-- The characteristic vector `(2 a, 2 b)` of the hyperbolic plane has `N = a b`. -/
theorem hyperbolic_charInteger (a b : ℤ) :
    selfPairing Hyp ![2 * a, 2 * b] - latticeSig Hyp = 8 * (a * b) := by
  rw [hyp_latticeSig]
  simp [selfPairing, Hyp, Fin.sum_univ_two]
  ring

/-! ## The period of `θ` -/

/-- The phase `exp (i θ N)`. -/
noncomputable def thetaPhase (θ : ℝ) (N : ℤ) : ℂ := Complex.exp (θ * N * Complex.I)

/-- All integers `N` that occur on symmetric unimodular forms. -/
def charIntegers : Set ℤ :=
  {N | ∃ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ), Mᵀ = M ∧ IsUnimodular M ∧ IsCharInteger M N}

/-- Every integer occurs, already on the hyperbolic plane with `c = (2 N, 2)`. -/
theorem charIntegers_eq_univ : charIntegers = Set.univ := by
  refine Set.eq_univ_of_forall fun N ↦ ⟨2, Hyp, ?_, ?_, ![2 * N, 2 * 1],
    (hyperbolic_isCharacteristic_iff _).mpr ⟨N, 1, rfl⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · exact .inr (by simp [Hyp, Matrix.det_fin_two])
  · rw [hyperbolic_charInteger, mul_one]

/-- For any set of integers containing `1`, two angles give the same phases if and only if they
differ by an integer multiple of `2 π`. -/
theorem thetaPhase_eq_iff_of_one_mem {S : Set ℤ} (hS : (1 : ℤ) ∈ S) (θ θ' : ℝ) :
    (∀ N ∈ S, thetaPhase θ N = thetaPhase θ' N) ↔
      ∃ k : ℤ, θ' = θ + k * (2 * Real.pi) := by
  constructor
  · intro h
    have h₁ := h 1 hS
    unfold thetaPhase at h₁
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h₁
    refine ⟨-k, ?_⟩
    have h₂ := congrArg Complex.im hk
    simp at h₂
    push_cast
    linarith
  · rintro ⟨k, rfl⟩ N -
    unfold thetaPhase
    refine Complex.exp_eq_exp_iff_exists_int.mpr ⟨-(k * N), ?_⟩
    push_cast
    ring

/-- For any set of integers containing `1`, the phases are invariant under `θ → -θ` if and only
if `θ` is an integer multiple of `π`. -/
theorem thetaPhase_neg_iff_of_one_mem {S : Set ℤ} (hS : (1 : ℤ) ∈ S) (θ : ℝ) :
    (∀ N ∈ S, thetaPhase θ N = thetaPhase (-θ) N) ↔ ∃ k : ℤ, θ = k * Real.pi := by
  rw [thetaPhase_eq_iff_of_one_mem hS]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨-k, by push_cast; linarith⟩
  · rintro ⟨k, hk⟩
    exact ⟨-k, by push_cast; linarith⟩

/-- Over all symmetric unimodular forms the period of `θ` is exactly `2 π`, and the phases are
invariant under `θ → -θ` exactly at the integer multiples of `π`. -/
theorem thetaPhase_lattices (θ θ' : ℝ) :
    ((∀ N ∈ charIntegers, thetaPhase θ N = thetaPhase θ' N) ↔
      ∃ k : ℤ, θ' = θ + k * (2 * Real.pi)) ∧
    ((∀ N ∈ charIntegers, thetaPhase θ N = thetaPhase (-θ) N) ↔ ∃ k : ℤ, θ = k * Real.pi) := by
  have h : (1 : ℤ) ∈ charIntegers := charIntegers_eq_univ ▸ Set.mem_univ _
  exact ⟨thetaPhase_eq_iff_of_one_mem h θ θ', thetaPhase_neg_iff_of_one_mem h θ⟩

attribute [local instance] SKEFTHawking.SpinSigmaRoute.chartR4 in
/-- The single closed manifold `S² × S²` already fixes the period `2 π` and the two invariant
angles `0` and `π` modulo `2 π`. -/
theorem thetaPhase_sphereProd (θ θ' : ℝ) :
    ((∀ N ∈ wuIntegers sphereProdOrientation SphereWitnessTowerInt.sphereProdIntH2Basis,
        thetaPhase θ N = thetaPhase θ' N) ↔ ∃ k : ℤ, θ' = θ + k * (2 * Real.pi)) ∧
    ((∀ N ∈ wuIntegers sphereProdOrientation SphereWitnessTowerInt.sphereProdIntH2Basis,
        thetaPhase θ N = thetaPhase (-θ) N) ↔ ∃ k : ℤ, θ = k * Real.pi) := by
  have h : (1 : ℤ) ∈
      wuIntegers sphereProdOrientation SphereWitnessTowerInt.sphereProdIntH2Basis :=
    sphereProd_wuIntegers.2 ▸ Set.mem_univ (1 : ℤ)
  exact ⟨thetaPhase_eq_iff_of_one_mem h θ θ', thetaPhase_neg_iff_of_one_mem h θ⟩

end SKEFTHawking.CharacteristicSquareManifold
