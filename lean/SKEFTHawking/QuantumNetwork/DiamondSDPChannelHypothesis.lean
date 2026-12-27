import SKEFTHawking.QuantumNetwork.DiamondSDPDuality
import SKEFTHawking.QuantumNetwork.UnitaryDiamond

/-!
# The one-sided diamond program needs trace-preserving maps: counterexamples

`diamondDist_eq_choiSDP` states `diamondDist Φ₁ Φ₂ = inf { ‖Tr₂ W‖ : W ⪰ 0, W ⪰ J(Φ₁) − J(Φ₂) }`
for two trace-preserving Kraus families. Neither hypothesis can be dropped.

Counterexamples, in every dimension `n ≥ 1`, with `0` the zero map (completely positive, not trace
preserving):

* `Φ₁ = id`, `Φ₂ = 0`: the supremum defining `diamondDist` is `1/2` (the output difference is the
  input state), the dual program is exactly `1` (`diamondDist_id_zero`, `choiDualValue_id_zero`,
  `diamondDist_ne_choiDualValue_id_zero`).
* `Φ₁ = 0`, `Φ₂ = id`: the supremum is again `1/2`, the dual program is `0`, so even the weak
  inequality `diamondDist ≤ choiDualValue` fails (`choiDualValue_zero_id`,
  `choiDualValue_lt_diamondDist_zero_id`).

Explanation, not proved here: for a fixed input the program's objective is the trace of the
positive part of the output difference `T`, and `tr T₊ = ½(‖T‖₁ + tr T)`, which is `½‖T‖₁` when
`tr T = 0`. The output difference is traceless for every input when `Tr₂ (J(Φ₁) − J(Φ₂)) = 0`
(`ptrace2_choiDiff_eq_zero` for two channels). In both examples the difference is `±id`, whose
outputs have trace `±1`. The positive statement for one linear map, with the hypothesis that it
annihilates the trace, is `isLeast_halfDiamondNorm_dual` (`DiamondHermitianPreserving.lean`).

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

/-- **Trace preservation of `Φ₂` cannot be dropped from `diamondDist_eq_choiSDP`:** for `Φ₁ = id`
and the zero map `Φ₂ = 0` the supremum is `1/2` and the dual program is at least `1`. -/
theorem diamondDist_ne_choiDualValue_id_zero [NeZero n] :
    diamondDist (unitaryKraus (1 : Matrix (Fin n) (Fin n) ℂ)) (zeroKraus n)
      ≠ choiDualValue (unitaryKraus (1 : Matrix (Fin n) (Fin n) ℂ)) (zeroKraus n) := by
  intro h
  have h1 := one_le_choiDualValue_id_zero (n := n)
  rw [← h, diamondDist_id_zero] at h1
  norm_num at h1

/-- **The dual value for `(id, 0)` is exactly `1`**: `W = J(id)` is feasible with `Tr₂ W = 1`. -/
theorem choiDualValue_id_zero [NeZero n] :
    choiDualValue (unitaryKraus (1 : Matrix (Fin n) (Fin n) ℂ)) (zeroKraus n) = 1 := by
  refine le_antisymm ?_ one_le_choiDualValue_id_zero
  have hid : IsKrausChannel (unitaryKraus (1 : Matrix (Fin n) (Fin n) ℂ)) :=
    isKrausChannel_unitaryKraus (one_mem _)
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  have h1 : ‖ptrace2 (choiMatrix (krausMap (unitaryKraus (1 : Matrix (Fin n) (Fin n) ℂ))))‖ = 1 := by
    rw [ptrace2_choiMatrix_krausMap hid]; exact norm_one
  rw [← h1]
  refine csInf_le ⟨0, ?_⟩ ⟨_, choiMatrix_krausMap_posSemidef _, ?_, rfl⟩
  · rintro r ⟨W, -, -, rfl⟩; exact norm_nonneg _
  · rw [krausMap_zeroKraus, choiMatrix_zero, sub_zero, sub_self]; exact Matrix.PosSemidef.zero

/-- **The dual value for `(0, id)` is `0`**: `W = 0` is feasible because `−J(id) ⪯ 0`. -/
theorem choiDualValue_zero_id [NeZero n] :
    choiDualValue (zeroKraus n) (unitaryKraus (1 : Matrix (Fin n) (Fin n) ℂ)) = 0 := by
  refine le_antisymm ?_ ?_
  · have h0 : ‖ptrace2 (0 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)‖ = 0 := by
      have : ptrace2 (0 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) = 0 := by
        ext a b; simp [ptrace2]
      rw [this, norm_zero]
    rw [← h0]
    refine csInf_le ⟨0, ?_⟩ ⟨0, Matrix.PosSemidef.zero, ?_, rfl⟩
    · rintro r ⟨W, -, -, rfl⟩; exact norm_nonneg _
    · rw [krausMap_zeroKraus, choiMatrix_zero, zero_sub, zero_sub, neg_neg]
      exact choiMatrix_krausMap_posSemidef _
  · exact le_csInf (choiDualValue_set_nonempty _ _)
      (by rintro r ⟨W, -, -, rfl⟩; exact norm_nonneg _)

/-- **Weak duality fails without trace preservation of `Φ₁`:** for `(0, id)` the dual program is
`0` while the supremum is `1/2`. -/
theorem choiDualValue_lt_diamondDist_zero_id [NeZero n] :
    choiDualValue (zeroKraus n) (unitaryKraus (1 : Matrix (Fin n) (Fin n) ℂ))
      < diamondDist (zeroKraus n) (unitaryKraus (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  rw [choiDualValue_zero_id, diamondDist_comm, diamondDist_id_zero]
  norm_num

end SKEFTHawking.QuantumNetwork
