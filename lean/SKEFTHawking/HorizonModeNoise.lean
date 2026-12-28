import SKEFTHawking.QuantumNetwork.AmplifierNoiseLimit

/-!
# Quanta and vacuum noise of a mode that leaves an absorbing horizon

In a linear system the outgoing mode is `b = ∑ i, (u i • a i + v i • a† i)`. The modes `a i` are
independent. Some are incoming sound, the others belong to the environment. A set `s` of modes has
the share `δ_s = ∑ i ∈ s, (|u i|² - |v i|²)` of the commutator.

* `output_comm`: `[b, b†] = ∑ i, (|u i|² - |v i|²)`, so the output is bosonic exactly if the shares
  add up to one (`output_comm_eq_one_iff`). For one pair of incoming modes with the amplitudes `α`
  and `β` this is `|α|² - |β|² = 1 - δ`, with the share `δ` of the environment (`share_compl`).
* `expect_occupation`: for uncorrelated modes with `n i` quanta the output has
  `∑ i, (|u i|² n i + |v i|² (n i + 1))` quanta. In the ground state only `∑ i, |v i|²` remains
  (`expect_occupation_vacuum`).
* `occupation_eq_of_annihilators`: an environment in its ground state that enters through its
  annihilators adds no quanta, whatever its share is. This assumption fails for damping close to the
  horizon. There the environment also enters through its creators, and it supplies `∑ i, |v i|²`
  quanta even in its ground state.
* `expect_symmetrized`: the symmetrized noise of a bosonic output is `1/2` plus the number of
  quanta. The environment of the previous item supplies half its share of it
  (`symmetrizedPart_eq_half_share`).
* `oscillatorModes`, `oscillatorState`: the modes of a harmonic oscillator and its energy
  eigenstates satisfy all assumptions, for every choice of the amplitudes and the numbers `n i`.

The operators are elements of any complex algebra and the state is a linear functional, so mixed
states are included. The linear relation between the modes is the model. It holds for one frequency
at a time and does not say how the share follows from a damping rate.

## References

* Robertson, Parentani, Phys. Rev. D 92, 044043 (2015), arXiv:1506.02287. Their Eq. (E.1) gives
  the occupation that the field approaches in equilibrium with the environment. It vanishes at zero
  temperature.
* Caves, Phys. Rev. D 26, 1817 (1982).
-/

namespace SKEFTHawking.HorizonModeNoise

noncomputable section

variable {A ι : Type*} [Ring A] [Algebra ℂ A] [Fintype ι] [DecidableEq ι]

/-- Independent bosonic modes and the amplitudes with which they enter the output. -/
structure LinearOutput (A ι : Type*) [Ring A] [Algebra ℂ A] [DecidableEq ι] where
  /-- Annihilators. -/
  a : ι → A
  /-- Creators. -/
  ad : ι → A
  /-- Amplitudes of the annihilators. -/
  u : ι → ℂ
  /-- Amplitudes of the creators. -/
  v : ι → ℂ
  comm : ∀ i j, a i * ad j - ad j * a i = if i = j then 1 else 0
  a_a : ∀ i j, a i * a j = a j * a i
  ad_ad : ∀ i j, ad i * ad j = ad j * ad i

namespace LinearOutput

variable (M : LinearOutput A ι)

/-- Annihilator of the output. -/
def b : A := ∑ i, (M.u i • M.a i + M.v i • M.ad i)

/-- Creator of the output. -/
def bd : A := ∑ i, (star (M.u i) • M.ad i + star (M.v i) • M.a i)

/-- Share of the modes in `s` in the commutator of the output. -/
def share (s : Finset ι) : ℝ := ∑ i ∈ s, (Complex.normSq (M.u i) - Complex.normSq (M.v i))

/-- The commutator of the output. -/
theorem output_comm : M.b * M.bd - M.bd * M.b = ((M.share Finset.univ : ℝ) : ℂ) • (1 : A) := by
  have key : ∀ i j, (M.u i • M.a i + M.v i • M.ad i) * (star (M.u j) • M.ad j + star (M.v j) • M.a j)
      - (star (M.u j) • M.ad j + star (M.v j) • M.a j) * (M.u i • M.a i + M.v i • M.ad i)
      = if i = j then
          ((Complex.normSq (M.u i) - Complex.normSq (M.v i) : ℝ) : ℂ) • (1 : A) else 0 := by
    intro i j
    have e : (M.u i • M.a i + M.v i • M.ad i) * (star (M.u j) • M.ad j + star (M.v j) • M.a j)
        - (star (M.u j) • M.ad j + star (M.v j) • M.a j) * (M.u i • M.a i + M.v i • M.ad i)
        = (M.u i * star (M.u j)) • (M.a i * M.ad j - M.ad j * M.a i)
          - (M.v i * star (M.v j)) • (M.a j * M.ad i - M.ad i * M.a j)
          + (M.u i * star (M.v j)) • (M.a i * M.a j - M.a j * M.a i)
          + (M.v i * star (M.u j)) • (M.ad i * M.ad j - M.ad j * M.ad i) := by
      simp only [add_mul, mul_add, smul_mul_smul_comm, smul_sub, mul_comm (star (M.u j)),
        mul_comm (star (M.v j))]
      abel
    rw [e, M.comm i j, M.comm j i, M.a_a i j, M.ad_ad i j]
    by_cases h : i = j
    · subst h
      simp only [ite_true, sub_self, smul_zero, add_zero, ← sub_smul]
      congr 1
      simp [Complex.mul_conj]
    · simp [h, Ne.symm h]
  unfold b bd share
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i j => (star (M.u i) • M.ad i + star (M.v i) • M.a i)
      * (M.u j • M.a j + M.v j • M.ad j)), ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, key]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.sum_smul, Complex.ofReal_sum]

/-- **The output is bosonic exactly if the shares add up to one.** -/
theorem output_comm_eq_one_iff [Nontrivial A] :
    M.b * M.bd - M.bd * M.b = 1 ↔ M.share Finset.univ = 1 := by
  rw [output_comm]
  constructor
  · intro h
    have h' : (((M.share Finset.univ : ℝ) : ℂ) - 1) • (1 : A) = 0 := by rw [sub_smul, h]; simp
    rcases smul_eq_zero.mp h' with h0 | h0
    · exact_mod_cast sub_eq_zero.mp h0
    · exact absurd h0 one_ne_zero
  · intro h
    rw [h]
    simp

/-- If the environment has the share `δ`, the other modes have the share `1 - δ`. -/
theorem share_compl (h : M.share Finset.univ = 1) (env : Finset ι) :
    M.share envᶜ = 1 - M.share env := by
  have := Finset.sum_add_sum_compl env
    (fun i => Complex.normSq (M.u i) - Complex.normSq (M.v i))
  unfold share at h ⊢
  linarith

/-- A normalized state in which the modes are uncorrelated and hold `n i` quanta. -/
structure Uncorrelated (n : ι → ℝ) where
  /-- Expectation value. -/
  φ : A →ₗ[ℂ] ℂ
  norm : φ 1 = 1
  ad_a : ∀ i j, φ (M.ad i * M.a j) = if i = j then (n i : ℂ) else 0
  a_a : ∀ i j, φ (M.a i * M.a j) = 0
  ad_ad : ∀ i j, φ (M.ad i * M.ad j) = 0

/-- Quanta that the modes in `s` add to the output. -/
def quantaPart (n : ι → ℝ) (s : Finset ι) : ℝ :=
  ∑ i ∈ s, (Complex.normSq (M.u i) * n i + Complex.normSq (M.v i) * (n i + 1))

/-- Part of the symmetrized noise of the output that the modes in `s` supply. -/
def symmetrizedPart (n : ι → ℝ) (s : Finset ι) : ℝ :=
  ∑ i ∈ s, (Complex.normSq (M.u i) + Complex.normSq (M.v i)) * (n i + 1 / 2)

variable {M} {n : ι → ℝ} (ψ : M.Uncorrelated n)

omit [Fintype ι] in
theorem expect_a_ad (i j : ι) :
    ψ.φ (M.a i * M.ad j) = if i = j then ((n i + 1 : ℝ) : ℂ) else 0 := by
  have h : M.a i * M.ad j = (if i = j then 1 else 0) + M.ad j * M.a i := by
    rw [← M.comm i j]; abel
  rw [h, map_add, ψ.ad_a]
  by_cases hij : i = j
  · subst hij
    simp [ψ.norm, add_comm]
  · simp [hij, Ne.symm hij]

/-- **Number of quanta of the output.** -/
theorem expect_occupation : ψ.φ (M.bd * M.b) = (M.quantaPart n Finset.univ : ℝ) := by
  have key : ∀ i j, ψ.φ ((star (M.u i) • M.ad i + star (M.v i) • M.a i)
      * (M.u j • M.a j + M.v j • M.ad j))
      = if i = j then ((Complex.normSq (M.u i) * n i
          + Complex.normSq (M.v i) * (n i + 1) : ℝ) : ℂ) else 0 := by
    intro i j
    simp only [add_mul, mul_add, smul_mul_smul_comm, map_add, map_smul, ψ.ad_a, ψ.a_a, ψ.ad_ad,
      expect_a_ad, smul_eq_mul, mul_zero, add_zero, zero_add]
    by_cases h : i = j
    · subst h
      simp only [ite_true, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one,
        ← Complex.mul_conj, Complex.star_def]
      ring
    · simp [h]
  unfold b bd quantaPart
  rw [Finset.sum_mul_sum]
  simp_rw [map_sum, key]
  simp

/-- With all modes in the ground state only the creators contribute. -/
theorem expect_occupation_vacuum (ψ : M.Uncorrelated 0) :
    ψ.φ (M.bd * M.b) = ((∑ i, Complex.normSq (M.v i) : ℝ) : ℂ) := by
  rw [expect_occupation]
  simp [quantaPart]

/-- **An environment in its ground state that enters through its annihilators adds no quanta.** -/
theorem occupation_eq_of_annihilators (env : Finset ι) (hn : ∀ i ∈ env, n i = 0)
    (hv : ∀ i ∈ env, M.v i = 0) : ψ.φ (M.bd * M.b) = (M.quantaPart n envᶜ : ℝ) := by
  rw [expect_occupation]
  congr 1
  unfold quantaPart
  rw [← Finset.sum_add_sum_compl env, add_eq_right]
  exact Finset.sum_eq_zero fun i hi => by simp [hn i hi, hv i hi]

omit [Fintype ι] in
/-- It supplies half its share of the symmetrized noise. -/
theorem symmetrizedPart_eq_half_share (env : Finset ι) (hn : ∀ i ∈ env, n i = 0)
    (hv : ∀ i ∈ env, M.v i = 0) : M.symmetrizedPart n env = M.share env / 2 := by
  unfold symmetrizedPart share
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i hi => by simp [hn i hi, hv i hi]; ring

/-- The parts of all modes add up to the symmetrized noise of the output. -/
theorem expect_symmetrized_eq_part :
    ψ.φ (M.bd * M.b + M.b * M.bd) / 2 = (M.symmetrizedPart n Finset.univ : ℝ) := by
  have h : M.b * M.bd = ((M.share Finset.univ : ℝ) : ℂ) • (1 : A) + M.bd * M.b := by
    rw [← output_comm]; abel
  have e : M.symmetrizedPart n Finset.univ
      = M.quantaPart n Finset.univ + M.share Finset.univ / 2 := by
    unfold symmetrizedPart quantaPart share
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h, map_add, map_add, map_smul, ψ.norm, expect_occupation, e]
  push_cast
  simp only [smul_eq_mul]
  ring

/-- **Symmetrized noise of a bosonic output.** The vacuum part is `1/2` for every share. -/
theorem expect_symmetrized (hb : M.b * M.bd - M.bd * M.b = 1) :
    ψ.φ (M.bd * M.b + M.b * M.bd) / 2 = 1 / 2 + (M.quantaPart n Finset.univ : ℝ) := by
  have h : M.b * M.bd = 1 + M.bd * M.b := by rw [← hb]; abel
  rw [h, map_add, map_add, ψ.norm, expect_occupation]
  ring

end LinearOutput

/-!
## The modes exist
-/

section Oscillator

open QuantumMechanics QuantumMechanics.HarmonicOscillator SpaceDHilbertSpace MeasureTheory
open SKEFTHawking.QuantumNetwork
open scoped InnerProductSpace

variable {d : ℕ} (Q : HarmonicOscillator d)

/-- The modes of a harmonic oscillator, with any amplitudes. -/
def oscillatorModes (u v : Fin d → ℂ) :
    LinearOutput (Module.End ℂ (SchwartzSubmodule d)) (Fin d) where
  a i := onSchwartz (Q.loweringCLM i)
  ad i := onSchwartz (Q.raisingCLM i)
  u := u
  v := v
  comm i j := by
    by_cases h : i = j
    · subst h
      simpa using onSchwartz_lowering_raising Q i
    · rw [ite_eq_right h, onSchwartz_raising_lowering Q (Ne.symm h), sub_self]
  a_a i j := onSchwartz_lowering_lowering Q i j
  ad_ad i j := onSchwartz_raising_raising Q i j

theorem inner_eigenstate (n m : Fin d → ℕ) :
    ⟪Q.eigenstate n, Q.eigenstate m⟫_ℂ = if n = m then 1 else 0 := by
  have h := Q.eigenstates_orthonormal (n := n) (n' := m)
  rw [← Submodule.coe_inner] at h
  rw [h, KroneckerDelta.kroneckerDelta]
  split_ifs <;> simp

theorem inner_real_smul_smul (r t : ℝ) (x y : SchwartzSubmodule d) :
    ⟪(r : ℂ) • x, (t : ℂ) • y⟫_ℂ = ((r * t : ℝ) : ℂ) * ⟪x, y⟫_ℂ := by
  have h1 := inner_smul_left (𝕜 := ℂ) x ((t : ℂ) • y) (r : ℂ)
  have h2 := inner_smul_right (𝕜 := ℂ) x y (t : ℂ)
  refine h1.trans ?_
  erw [h2]
  simp
  ring

theorem schwartzEquiv_real_smul (r : ℝ) (f : SchwartzMap (Space d) ℂ) :
    schwartzEquiv (volume : Measure (Space d)) (r • f) = (r : ℂ) • schwartzEquiv volume f := by
  rw [← map_smul]
  congr 1

theorem lowering_eigenstate (i : Fin d) (n : Fin d → ℕ) :
    onSchwartz (Q.loweringCLM i) (Q.eigenstate n)
      = ((Real.sqrt (n i) : ℝ) : ℂ) • Q.eigenstate (Function.update n i (n i - 1)) := by
  simp [onSchwartz, eigenstate_eq, Q.lowering_eigenfunction, schwartzEquiv_real_smul]

theorem raising_eigenstate (i : Fin d) (n : Fin d → ℕ) :
    onSchwartz (Q.raisingCLM i) (Q.eigenstate n)
      = ((Real.sqrt (n i + 1) : ℝ) : ℂ) • Q.eigenstate (Function.update n i (n i + 1)) := by
  simp [onSchwartz, eigenstate_eq, Q.raising_eigenfunction, schwartzEquiv_real_smul]

/-- The energy eigenstate with `n i` quanta in the mode `i`. -/
def oscillatorState (u v : Fin d → ℂ) (n : Fin d → ℕ) :
    (oscillatorModes Q u v).Uncorrelated (fun i => (n i : ℝ)) where
  φ :=
    { toFun := fun X => ⟪Q.eigenstate n, X (Q.eigenstate n)⟫_ℂ
      map_add' := fun X Y => by rw [LinearMap.add_apply, inner_add_right]
      map_smul' := fun r X => by rw [LinearMap.smul_apply, inner_smul_right]; rfl }
  norm := by
    change ⟪Q.eigenstate n, Q.eigenstate n⟫_ℂ = 1
    rw [inner_eigenstate, ite_eq_left rfl]
  ad_a i j := by
    change ⟪Q.eigenstate n, onSchwartz (Q.raisingCLM i) (onSchwartz (Q.loweringCLM j) _)⟫_ℂ = _
    rw [← onSchwartz_lowering_adjoint, lowering_eigenstate, lowering_eigenstate,
      inner_real_smul_smul, inner_eigenstate]
    by_cases h : i = j
    · subst h
      simp only [ite_true, mul_one]
      rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
    · rw [ite_eq_right h]
      rcases Nat.eq_zero_or_pos (n i) with h0 | hpos
      · simp [h0]
      · have hne : Function.update n i (n i - 1) ≠ Function.update n j (n j - 1) := fun he => by
          have := congrFun he i
          rw [Function.update_self, Function.update_of_ne h] at this
          omega
        rw [ite_eq_right hne]
        simp
  a_a i j := by
    change ⟪Q.eigenstate n, onSchwartz (Q.loweringCLM i) (onSchwartz (Q.loweringCLM j) _)⟫_ℂ = 0
    rw [← onSchwartz_raising_adjoint, raising_eigenstate, lowering_eigenstate,
      inner_real_smul_smul, inner_eigenstate]
    have hne : Function.update n i (n i + 1) ≠ Function.update n j (n j - 1) := fun he => by
      have := congrFun he i
      by_cases h : i = j
      · subst h
        simp only [Function.update_self] at this
        omega
      · rw [Function.update_self, Function.update_of_ne h] at this
        omega
    rw [ite_eq_right hne]
    simp
  ad_ad i j := by
    change ⟪Q.eigenstate n, onSchwartz (Q.raisingCLM i) (onSchwartz (Q.raisingCLM j) _)⟫_ℂ = 0
    rw [← onSchwartz_lowering_adjoint, lowering_eigenstate, raising_eigenstate,
      inner_real_smul_smul, inner_eigenstate]
    have hne : Function.update n i (n i - 1) ≠ Function.update n j (n j + 1) := fun he => by
      have := congrFun he j
      by_cases h : i = j
      · subst h
        simp only [Function.update_self] at this
        omega
      · rw [Function.update_self, Function.update_of_ne (Ne.symm h)] at this
        omega
    rw [ite_eq_right hne]
    simp

end Oscillator

end

end SKEFTHawking.HorizonModeNoise
