import SKEFTHawking.QuantumNetwork.DiamondSDPDuality
import SKEFTHawking.QuantumNetwork.UnitaryDiamond

/-!
# The one-sided diamond program needs trace-preserving maps: a counterexample

`diamondDist_eq_choiSDP` states `diamondDist Φ₁ Φ₂ = inf { ‖Tr₂ W‖ : W ⪰ 0, W ⪰ J(Φ₁) − J(Φ₂) }`
for two trace-preserving Kraus families. The hypothesis cannot be dropped: for a general
Hermiticity-preserving difference the one-sided program is not half the stabilized trace norm.

Counterexample: `Φ₁ = id` and `Φ₂ = 0` (the zero map, completely positive but not trace
preserving), in any dimension `n ≥ 1`. The supremum defining `diamondDist` is `1/2`, because the
output difference is the input state itself, of trace norm `1`. The dual program has value at
least `1`, because `W ⪰ J(id)` forces `tr W ≥ n`.

* `diamondDist_id_zero` : `diamondDist id 0 = 1/2`.
* `one_le_choiDualValue_id_zero` : `1 ≤ choiDualValue id 0`.
* `diamondDist_ne_choiDualValue_id_zero` : the two differ.

The reason is that the program computes the largest trace of the positive part of the output
difference, which is half the trace norm exactly when the difference is traceless, that is when
`Tr₂ (J(Φ₁) − J(Φ₂)) = 0` (`ptrace2_choiDiff_eq_zero` for two channels).

Invariants: kernel-pure `{propext, Classical.choice, Quot.sound}`; no project-local axioms;
no `maxHeartbeats`; no `native_decide`.
-/

namespace SKEFTHawking.QuantumNetwork

open Matrix
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {n : ℕ}

/-- The one-operator zero family: the zero map. -/
def zeroKraus (n : ℕ) : Fin 1 → Matrix (Fin n) (Fin n) ℂ := fun _ => 0

theorem krausMap_zeroKraus : krausMap (zeroKraus n) = fun _ => 0 := by
  funext ρ
  simp [krausMap, zeroKraus]

theorem not_isKrausChannel_zeroKraus [NeZero n] : ¬ IsKrausChannel (zeroKraus n) := by
  intro h
  simp [IsKrausChannel, zeroKraus] at h

/-- **`diamondDist id 0 = 1/2`**: every output difference is the input state. -/
theorem diamondDist_id_zero [NeZero n] :
    diamondDist (unitaryKraus (1 : Matrix (Fin n) (Fin n) ℂ)) (zeroKraus n) = 1 / 2 := by
  have hval : ∀ ρ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ, IsDensityOperator ρ →
      traceDist (krausMap (tensorKraus (unitaryKraus (1 : Matrix (Fin n) (Fin n) ℂ))) ρ)
        (krausMap (tensorKraus (zeroKraus n)) ρ) = 1 / 2 := by
    intro ρ hρ
    have h2 : krausMap (tensorKraus (zeroKraus n)) ρ = 0 := by
      simp [krausMap, tensorKraus, zeroKraus]
    rw [krausMap_tensorKraus_unitaryKraus, h2, Matrix.one_kronecker_one, Matrix.one_mul,
      Matrix.conjTranspose_one, Matrix.mul_one]
    unfold traceDist
    rw [sub_zero, traceNorm_posSemidef hρ.1, hρ.2, Complex.one_re, mul_one]
  unfold diamondDist
  have hset : {d | ∃ ρ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ, IsDensityOperator ρ ∧
      d = traceDist (krausMap (tensorKraus (unitaryKraus (1 : Matrix (Fin n) (Fin n) ℂ))) ρ)
        (krausMap (tensorKraus (zeroKraus n)) ρ)} = {1 / 2} := by
    ext d
    constructor
    · rintro ⟨ρ, hρ, rfl⟩; exact hval ρ hρ
    · rintro rfl
      exact ⟨_, isDensityOperator_maxEntangled, (hval _ isDensityOperator_maxEntangled).symm⟩
  rw [hset, csSup_singleton]

/-- **`1 ≤ choiDualValue id 0`**: a feasible `W ⪰ J(id)` has `tr W ≥ tr J(id) = n`, and
`tr W ≤ n ‖Tr₂ W‖`. -/
theorem one_le_choiDualValue_id_zero [NeZero n] :
    1 ≤ choiDualValue (unitaryKraus (1 : Matrix (Fin n) (Fin n) ℂ)) (zeroKraus n) := by
  refine le_csInf (choiDualValue_set_nonempty _ _) ?_
  rintro r ⟨W, hW, hWC, rfl⟩
  have hid : IsKrausChannel (unitaryKraus (1 : Matrix (Fin n) (Fin n) ℂ)) :=
    isKrausChannel_unitaryKraus (one_mem _)
  rw [krausMap_zeroKraus, choiMatrix_zero, sub_zero] at hWC
  have htr : (n : ℝ) ≤ W.trace.re := by
    have h := hWC.trace_nonneg
    rw [Matrix.trace_sub, ← trace_ptrace2 (choiMatrix _), ptrace2_choiMatrix_krausMap hid,
      Matrix.trace_one, Fintype.card_fin] at h
    have h2 := (Complex.le_def.mp h).1
    simpa using h2
  have hb := dualObjective_trace_bound hW
  rw [Fintype.card_fin] at hb
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  nlinarith [hb, htr]

/-- **The channel hypothesis of `diamondDist_eq_choiSDP` cannot be dropped:** for `Φ₁ = id` and
the zero map `Φ₂ = 0` the supremum is `1/2` and the dual program is at least `1`. -/
theorem diamondDist_ne_choiDualValue_id_zero [NeZero n] :
    diamondDist (unitaryKraus (1 : Matrix (Fin n) (Fin n) ℂ)) (zeroKraus n)
      ≠ choiDualValue (unitaryKraus (1 : Matrix (Fin n) (Fin n) ℂ)) (zeroKraus n) := by
  intro h
  have h1 := one_le_choiDualValue_id_zero (n := n)
  rw [← h, diamondDist_id_zero] at h1
  norm_num at h1

end SKEFTHawking.QuantumNetwork
