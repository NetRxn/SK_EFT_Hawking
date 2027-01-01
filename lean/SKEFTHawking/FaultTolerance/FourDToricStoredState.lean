/-
Six qubits stored in the four-dimensional toric code without correction during the storage.

`FourDToricMemory` bounds the probability that two random bit strings, the `X` and the `Z` part
of a Pauli error, are decoded to the wrong class. Here this becomes a statement about the stored
quantum state: the half diamond distance between storage for the time `t` followed by the two
decoders and ideal storage, with every reference system that is entangled with the code.

* `CSSCode.rectDiamondDist_recoveredLaw`: for a Pauli error with any law on finitely many labels
  the distance is the probability of a logical failure.
* `FourDToric.dim_stored`, `FourDToric.exists_encoder`: the stored space has dimension `2 ^ 6`.
* `FourDToric.rectDiamondDist_passiveKraus_le`: for `x = exp (-2βJ)`, `7x < 1`, `1 ≤ ℓ < L` and
  `ε = clusterBound L ℓ x < 1` the distance at time `t` is at most `768 r t L⁴ ε / (1 - ε)`.
* `FourDToric.exists_exponential_storage`: for `ln 7 < 2βJ` there is `b > 1` such that for every
  `δ > 0` on large tori the distance is at most `δ` at all times with `r t ≤ b ^ L`.
* `FourDToric.heatBath_ten_rectDiamondDist_le`: a numerical instance. Its start contains errors
  (`FourDToric.single_mem_sectorX`, `FourDToric.single_mem_sectorZ`).

What is assumed about the noise. Two independent baths, one of `X` flips and one of `Z` flips,
act on the qubits. The error is the Pauli operator `X(a) Z(b)`, where `a` and `b` are
independent classical Markov chains with single flips and detailed balance for the energy of
the violated checks. At time zero `a` and `b` are thermal within the trivial sector and
independent of the encoded state. So the law of the error does not depend on the encoded state
(`FourDToric.bathLaw` does not mention it). This is a modelling assumption and is not derived
from a quantum master equation in this file. Two results of `ThermalChecks` support it, for the
heat bath only; for other rates it is an assumption:

* `heatBath_flip_congr`: the heat-bath rate of a flip depends on the violated checks only;
* `law_heatBath_add`: if the qubits carry `c + e`, where `c` violates no check, the error `e` has
  the same law for every `c`. This is about one bit string `c` at a time; superpositions of the
  strings `c` are not covered by it.

No Hamiltonian evolution is included. This is harmless: each code space shifted by a Pauli
operator lies in one eigenspace of the code Hamiltonian, so the evolution would give each Kraus
operator a phase only.

The decoders act once, at the time `t`, on the true violated checks. That this measurement and
correction act on the state as the Pauli operators `CSSCode.residual` is part of the definition
of the channel `passiveKraus`, as in `EncodedPauliDistance`. `SyndromeRecovery` proves it for one
perfect measurement of all checks, and `JointBath` derives `bathLaw` for the heat bath from a
Lindblad equation.

Prior work: Dennis, Kitaev, Landahl and Preskill, J. Math. Phys. 43, 4452 (2002); Alicki,
Horodecki, Horodecki and Horodecki, Open Syst. Inf. Dyn. 17, 1 (2010), who treat the quantum
dynamics. Nothing here is claimed as new.
-/

import SKEFTHawking.FaultTolerance.EncodedPauliDistance
import SKEFTHawking.FaultTolerance.FourDToricMemory

noncomputable section

namespace SKEFTHawking.FaultTolerance

open Finset Matrix ReversibleExit SKEFTHawking.QuantumNetwork

/-! ### The law of the operator left after decoding -/

namespace CSSCode

variable {ι ρ ρ' : Type*} [Fintype ι] [DecidableEq ι]

/-- The law of the operator left on the qubits if the Pauli error `X(p.1) Z(p.2)` has the
probability `w p` and the corrections `DX`, `DZ` are applied. This is the finite-sum form of
`residualLaw`: a law `w` on labels takes the place of a random variable. -/
def recoveredLaw (Q : CSSCode ρ ρ' ι) (DX : (ρ' → ZMod 2) → ι → ZMod 2)
    (DZ : (ρ → ZMod 2) → ι → ZMod 2) (w : PauliLabel ι → ℝ) : PauliLabel ι → ℝ := fun a =>
  ∑ p, if Q.residual DX DZ p.1 p.2 = a then w p else 0

variable (Q : CSSCode ρ ρ' ι) (DX : (ρ' → ZMod 2) → ι → ZMod 2) (DZ : (ρ → ZMod 2) → ι → ZMod 2)
  {w : PauliLabel ι → ℝ}

/-- The law after decoding has nonnegative weights. -/
theorem recoveredLaw_nonneg (hw : ∀ p, 0 ≤ w p) (a : PauliLabel ι) :
    0 ≤ Q.recoveredLaw DX DZ w a :=
  sum_nonneg fun p _ => by split_ifs; exacts [hw p, le_rfl]

/-- Decoding keeps the total weight. -/
theorem sum_recoveredLaw (w : PauliLabel ι → ℝ) : ∑ a, Q.recoveredLaw DX DZ w a = ∑ p, w p := by
  simp only [recoveredLaw]
  rw [sum_comm]
  simp

open Classical in
/-- **Half diamond distance and logical failures, for a law on finitely many errors.** The
distance between storage with Pauli errors of law `w` followed by the two corrections and
ideal storage is the probability of a logical failure. -/
theorem rectDiamondDist_recoveredLaw (hw : ∀ p, 0 ≤ w p) (hw1 : ∑ p, w p = 1) {n : ℕ}
    {V : Matrix (Bits ι) (Fin n) ℂ} (hV : IsCodeIsometry (rowSpace Q.HX) (rowSpace Q.HZ) V)
    (num : Fin (2 ^ Fintype.card ι) ≃ Bits ι) :
    rectDiamondDist (storedKraus num (Q.recoveredLaw DX DZ w) V) (idealKraus num V) =
      ∑ p with Q.LogicalFailure DX DZ p.1 p.2, w p := by
  rw [rectDiamondDist_storedKraus num Q.rowSpace_orthogonal hV (Q.recoveredLaw_nonneg DX DZ hw)
    ((Q.sum_recoveredLaw DX DZ w).trans hw1), failureMass, sum_filter]
  have h : ∀ a : PauliLabel ι, (if a ∈ (rowSpace Q.HX).prod (rowSpace Q.HZ) then 0
      else Q.recoveredLaw DX DZ w a) = ∑ p, if Q.residual DX DZ p.1 p.2 = a then
        (if a ∈ (rowSpace Q.HX).prod (rowSpace Q.HZ) then 0 else w p) else 0 := fun a => by
    by_cases ha : a ∈ (rowSpace Q.HX).prod (rowSpace Q.HZ)
    · simp [ha]
    · simp only [ha, ite_false, recoveredLaw]
  rw [sum_congr rfl fun a _ => h a, sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_ite_eq, ite_eq_left (mem_univ _)]
  simp only [logicalFailure_iff, ite_not]

end CSSCode

/-! ### The flips do not see the encoded state -/

namespace ThermalChecks

variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ]

/-- The thermal weight depends on the violated checks only. -/
theorem thermal_congr {H : Matrix ρ ι (ZMod 2)} {e e' : ι → ZMod 2} (h : H *ᵥ e = H *ᵥ e')
    (β J : ℝ) : thermal H β J e = thermal H β J e' := by
  rw [thermal, thermal, energy, energy, h]

private theorem heatBath_of_ne (H : Matrix ρ ι (ZMod 2)) (β J r : ℝ) {e e' : ι → ZMod 2}
    (h : e ≠ e') [Decidable (∃ i, e' = e + Pi.single i 1)] :
    heatBath H β J r e e' = if ∃ i, e' = e + Pi.single i 1 then
      r * thermal H β J e' / (thermal H β J e + thermal H β J e') else 0 := by
  refine (ite_eq_right h).trans ?_
  by_cases h1 : ∃ i, e' = e + Pi.single i 1
  · rw [ite_eq_left h1]; exact ite_eq_left h1
  · rw [ite_eq_right h1]; exact ite_eq_right h1

/-- The heat-bath rate of one flip. -/
theorem heatBath_flip (H : Matrix ρ ι (ZMod 2)) (β J r : ℝ) (e : ι → ZMod 2) (i : ι) :
    heatBath H β J r e (e + Pi.single i 1) = r * thermal H β J (e + Pi.single i 1) /
      (thermal H β J e + thermal H β J (e + Pi.single i 1)) := by
  classical
  have hne : e ≠ e + Pi.single i 1 := fun hx => by
    have h1 := congrFun hx i
    rw [Pi.add_apply, Pi.single_eq_same] at h1
    exact one_ne_zero (left_eq_add.1 h1)
  rw [heatBath_of_ne _ _ _ _ hne, ite_eq_left ⟨i, rfl⟩]

/-- **The rate of a flip depends on the violated checks only.** -/
theorem heatBath_flip_congr {H : Matrix ρ ι (ZMod 2)} {e e' : ι → ZMod 2} (h : H *ᵥ e = H *ᵥ e')
    (β J r : ℝ) (i : ι) :
    heatBath H β J r e (e + Pi.single i 1) = heatBath H β J r e' (e' + Pi.single i 1) := by
  have h1 : H *ᵥ (e + Pi.single i 1) = H *ᵥ (e' + Pi.single i 1) := by
    rw [mulVec_add, mulVec_add, h]
  rw [heatBath_flip, heatBath_flip, thermal_congr h, thermal_congr h1]

/-- The heat-bath rates do not change if a bit string without violated checks is added. -/
theorem heatBath_add_right {H : Matrix ρ ι (ZMod 2)} {c : ι → ZMod 2} (hc : H *ᵥ c = 0)
    {β J r : ℝ} (hr : 0 ≤ r) (e e' : ι → ZMod 2) :
    heatBath H β J r (e + c) (e' + c) = heatBath H β J r e e' := by
  classical
  have hth : ∀ x, thermal H β J (x + c) = thermal H β J x := fun x =>
    thermal_congr (by rw [mulVec_add, hc, add_zero]) β J
  have hoff : ∀ x y, x ≠ y → heatBath H β J r (x + c) (y + c) = heatBath H β J r x y :=
    fun x y hxy => by
      have hiff : (∃ i, y + c = x + c + Pi.single i 1) ↔ ∃ i, y = x + Pi.single i 1 :=
        exists_congr fun i => by rw [add_right_comm, add_left_inj]
      rw [heatBath_of_ne _ _ _ _ hxy, heatBath_of_ne _ _ _ _ fun h => hxy (add_right_cancel h),
        hth, hth, if_congr hiff rfl rfl]
  by_cases h : e = e'
  · subst h
    have hrow := (heatBath_spec H β J hr).1.row_sum
    have h1 := hrow (e + c)
    have h2 := hrow e
    rw [← Equiv.sum_comp (Equiv.addRight c), ← add_sum_erase _ _ (mem_univ e)] at h1
    rw [← add_sum_erase _ _ (mem_univ e)] at h2
    have h3 : ∑ y ∈ univ.erase e, heatBath H β J r (e + c) (Equiv.addRight c y) =
        ∑ y ∈ univ.erase e, heatBath H β J r e y :=
      sum_congr rfl fun y hy => hoff e y (ne_of_mem_erase hy).symm
    rw [h3, Equiv.coe_addRight] at h1
    linarith
  · exact hoff e e' h

/-- **The flip process is the same for every encoded bit string.** Let the qubits carry the
bit string `c + e` with `H c = 0`, and let the heat bath act on `c + e`. If `c + e` starts
in the thermal law conditioned on `c + G`, then `e` has at every time the law that it has for
`c = 0`. -/
theorem law_heatBath_add {H : Matrix ρ ι (ZMod 2)} {c : ι → ZMod 2} (hc : H *ᵥ c = 0)
    {β J r : ℝ} (hr : 0 ≤ r) (G : Finset (ι → ZMod 2)) (t : ℝ) (e : ι → ZMod 2) :
    law (heatBath H β J r) (thermal H β J) (G.image (· + c)) t (e + c) =
      law (heatBath H β J r) (thermal H β J) G t e := by
  have hth : ∀ x, thermal H β J (x + c) = thermal H β J x := fun x =>
    thermal_congr (by rw [mulVec_add, hc, add_zero]) β J
  have hpow : ∀ (k : ℕ) (x y : ι → ZMod 2), ((t • heatBath H β J r) ^ k) (x + c) (y + c) =
      ((t • heatBath H β J r) ^ k) x y := by
    intro k
    induction k with
    | zero => intro x y; simp [Matrix.one_apply]
    | succ k ih =>
      intro x y
      rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (Equiv.addRight c)]
      refine sum_congr rfl fun z _ => ?_
      rw [Equiv.coe_addRight, ih, Matrix.smul_apply, Matrix.smul_apply, heatBath_add_right hc hr]
  have hexp : ∀ x y : ι → ZMod 2, NormedSpace.exp (t • heatBath H β J r) (x + c) (y + c) =
      NormedSpace.exp (t • heatBath H β J r) x y := fun x y => by
    have h := hasSum_exp_apply (t • heatBath H β J r) (x + c) (y + c)
    simp only [hpow] at h
    exact h.unique (hasSum_exp_apply _ x y)
  have hinj : Set.InjOn (· + c) (G : Set (ι → ZMod 2)) := (add_left_injective c).injOn
  rw [law, law, sum_image hinj, sum_image hinj]
  simp only [hth, hexp]

end ThermalChecks

/-! ### Small errors -/

namespace TorusCells

variable {n L : ℕ} [NeZero L]

/-- Without violated edges the decoder does nothing. -/
theorem decode_zero : decode (0 : Cell n L 1 → ZMod 2) = 0 := by
  have hc : clusters (bdMatrix n L 0) (binSupp (0 : Cell n L 1 → ZMod 2)) = ∅ := by
    refine eq_empty_of_forall_notMem fun C hC => ?_
    obtain ⟨h1, h2, -⟩ := mem_clusters.1 hC
    obtain ⟨e, he⟩ := h2
    simpa using h1 he
  rw [decode, hc, sum_empty]

/-- A closed set of faces is its own residual. -/
theorem residual_of_closed {e : Cell n L 2 → ZMod 2} (he : bdMatrix n L 1 *ᵥ e = 0) :
    residual e = e := by rw [residual, he, decode_zero, add_zero]

/-- If fewer than `ℓ` edges are violated, all clusters have fewer than `ℓ` edges. -/
theorem smallClusters_of_card_lt {ℓ : ℕ} {e : Cell n L 2 → ZMod 2} (h : (syndrome e).card < ℓ) :
    SmallClusters ℓ e := fun _ hT _ _ => (card_le_card hT).trans_lt h

end TorusCells

namespace FourDToric

open TorusCells ThermalChecks

variable {L : ℕ} [NeZero L]

/-- **The start contains errors.** For `5 ≤ ℓ < L` the trivial sector contains every single
`X` flip, and a single `X` flip violates a check. -/
theorem single_mem_sectorX {ℓ : ℕ} (hℓ : 5 ≤ ℓ) (hℓL : ℓ < L) (f : Face L) :
    Pi.single f 1 ∈ sectorX L ℓ 0 ∧ (code L).HZ *ᵥ Pi.single f 1 ≠ 0 := by
  have h0 : bdMatrix 4 L 1 *ᵥ (0 : Face L → ZMod 2) = 0 := mulVec_zero _
  have hs0 : SmallClusters ℓ (0 : Face L → ZMod 2) := smallClusters_of_card_lt (by
    rw [syndrome, h0]; simp [binSupp]; omega)
  have hs1 : SmallClusters ℓ (Pi.single f 1 : Face L → ZMod 2) := smallClusters_of_card_lt (by
    rw [syndrome, mulVec_single_one]
    exact (code_degrees.2.2.1 f).trans_lt (by omega))
  constructor
  · simp only [sectorX, mem_filter, mem_univ, true_and]
    refine ⟨hs1, ?_⟩
    obtain ⟨b, hb⟩ := residual_flip hℓL hs0 (f := f) (by rwa [zero_add])
    rw [residual_of_closed h0, zero_add, zero_add] at hb
    rw [add_zero]
    exact mem_rowSpace_HX.2 ⟨b, hb⟩
  · obtain ⟨q, S, hS⟩ := f
    obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 hS
    intro h
    have h1 := congrFun h (q, ⟨{j}, card_singleton j⟩)
    rw [mulVec_single_one] at h1
    have h2 := bdMatrix_apply_insert (L := L) (p := q) (q := q) (S := {j}) (i := i)
      (by simpa using hij) (card_singleton j) hS
    have : Fact (1 < L) := ⟨by omega⟩
    have h3 : q ≠ Function.update q i (q i - 1) := fun h3 => by
      have h4 := congrFun h3 i
      rw [Function.update_self] at h4
      exact one_ne_zero (sub_eq_self.1 h4.symm)
    rw [ite_eq_left rfl, ite_eq_right h3, add_zero] at h2
    exact one_ne_zero (h2.symm.trans h1)

/-- The statement of `single_mem_sectorX` for a single `Z` flip, by duality. -/
theorem single_mem_sectorZ {ℓ : ℕ} (hℓ : 5 ≤ ℓ) (hℓL : ℓ < L) (f : Face L) :
    Pi.single f 1 ∈ sectorZ L ℓ 0 ∧ (code L).HX *ᵥ Pi.single f 1 ≠ 0 := by
  have hd : (Pi.single f 1 : Face L → ZMod 2) ∘ dualFace = Pi.single (dualFace.symm f) 1 := by
    funext f'
    simp [Pi.single_apply, Equiv.eq_symm_apply]
  obtain ⟨h1, h2⟩ := single_mem_sectorX hℓ hℓL (dualFace.symm f)
  constructor
  · simp only [sectorX, sectorZ, mem_filter, mem_univ, true_and, decodeZ_mem_iff, hd] at h1 ⊢
    exact h1
  · intro h
    refine h2 ?_
    rw [← hd, ← HX_mulVec_dual, h]
    rfl

/-! ### The stored space -/

/-- **Six logical qubits.** The stored space has dimension `64 = 2 ^ 6`. -/
theorem dim_stored {n : ℕ} {V : Matrix (Bits (Face L)) (Fin n) ℂ}
    (hV : IsCodeIsometry (CSSCode.rowSpace (code L).HX) (CSSCode.rowSpace (code L).HZ) V) :
    n = 64 := by
  set A := CSSCode.rowSpace (code L).HX with hA
  set B := CSSCode.rowSpace (code L).HZ with hB
  set Z := LinearMap.ker (code L).HZ.mulVecLin with hZ
  have hAZ : ∀ a ∈ A, (code L).HZ *ᵥ a = 0 := fun a ha => by
    obtain ⟨b, rfl⟩ := mem_rowSpace_HX.1 ha
    change bdMatrix 4 L 1 *ᵥ _ = 0
    rw [mulVec_mulVec, bdMatrix_mul_bdMatrix, zero_mulVec]
  have hinv : ∀ (a : Face L → ZMod 2) (w : Pair → ZMod 2), a + flat L w + flat L w = a :=
    fun a w => by rw [add_assoc, bits_add_self, add_zero]
  -- closed strings are a boundary plus flat tori, in one way
  let g : A × (Pair → ZMod 2) → Z := fun x => ⟨x.1 + flat L x.2, by
    rw [hZ, LinearMap.mem_ker, mulVecLin_apply, mulVec_add, hAZ _ x.1.2, HZ_mulVec_flat,
      add_zero]⟩
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨⟨a, ha⟩, w⟩ ⟨⟨a', ha'⟩, w'⟩ h
      have h1 : a + flat L w = a' + flat L w' := congrArg Subtype.val h
      have hc : (code L).HZ *ᵥ (a + flat L w) = 0 := by
        rw [mulVec_add, hAZ _ ha, HZ_mulVec_flat, add_zero]
      obtain rfl := (existsUnique_flat hc).unique (y₁ := w) (y₂ := w')
        (by rw [hinv]; exact ha) (by rw [h1, hinv]; exact ha')
      obtain rfl := add_right_cancel h1
      rfl
    · rintro ⟨c, hc⟩
      obtain ⟨w, hw, -⟩ := existsUnique_flat (L := L) (c := c) hc
      exact ⟨(⟨_, hw⟩, w), Subtype.ext (hinv c w)⟩
  have h1 : Nat.card Z = Nat.card A * 64 := by
    rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_prod, Nat.card_eq_fintype_card
      (α := Pair → ZMod 2), Fintype.card_fun, Fintype.card_finset_len, ZMod.card, Fintype.card_fin]
    norm_num [Nat.choose]
  have h2 : Nat.card Z * Nat.card B = 2 ^ Fintype.card (Face L) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Z),
      Module.natCard_eq_pow_finrank (K := ZMod 2) (V := B), Nat.card_zmod, ← pow_add]
    congr 1
    have h3 := LinearMap.finrank_range_add_finrank_ker (code L).HZ.mulVecLin
    have h4 : Module.finrank (ZMod 2) B = (code L).HZ.rank := finrank_span_range_row _
    rw [Module.finrank_fintype_fun_eq_card] at h3
    rw [h4, ← finrank_range_mulVecLin, add_comm]
    exact h3
  have h3 := hV.dim_eq
  have h4 : ((2 : ℂ) ^ Fintype.card (Face L)) = Nat.card A * 64 * Nat.card B := by
    exact_mod_cast (h2.symm.trans (by rw [h1]))
  have hA0 : (Nat.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hB0 : (Nat.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [h4] at h3
  have h5 : (n : ℂ) = 64 := by rw [h3]; field_simp
  exact_mod_cast h5

/-- An isometry from six qubits onto the code space exists. -/
theorem exists_encoder (L : ℕ) [NeZero L] : ∃ V : Matrix (Bits (Face L)) (Fin 64) ℂ,
    IsCodeIsometry (CSSCode.rowSpace (code L).HX) (CSSCode.rowSpace (code L).HZ) V := by
  obtain ⟨n, V, hV⟩ := exists_isCodeIsometry (code L).rowSpace_orthogonal
  obtain rfl := dim_stored hV
  exact ⟨V, hV⟩

/-! ### Passive storage -/

/-- The law of the Pauli error `X(p.1) Z(p.2)` at time `t`. Two independent baths with the
generators `QX` and `QZ` flip the two bit strings. Both start from the thermal law
conditioned on the trivial sector with clusters of fewer than `ℓ` violated checks. This law
does not refer to the stored state. -/
def bathLaw (L : ℕ) [NeZero L] (QX QZ : Matrix (Face L → ZMod 2) (Face L → ZMod 2) ℝ)
    (β J : ℝ) (ℓ : ℕ) (t : ℝ) : PauliLabel (Face L) → ℝ := fun p =>
  law QX (thermal (code L).HZ β J) (sectorX L ℓ 0) t p.1 *
    law QZ (thermal (code L).HX β J) (sectorZ L ℓ 0) t p.2

/-- The error law has nonnegative weights that add up to one. -/
theorem bathLaw_spec {QX QZ : Matrix (Face L → ZMod 2) (Face L → ZMod 2) ℝ}
    (hQX : IsGenerator QX) (hQZ : IsGenerator QZ) (β J : ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {t : ℝ}
    (ht : 0 ≤ t) : (∀ p, 0 ≤ bathLaw L QX QZ β J ℓ t p) ∧ ∑ p, bathLaw L QX QZ β J ℓ t p = 1 := by
  refine ⟨fun p => mul_nonneg
    (law_nonneg hQX.rate_nonneg (fun e => (thermal_pos _ β J e).le) _ ht _)
    (law_nonneg hQZ.rate_nonneg (fun e => (thermal_pos _ β J e).le) _ ht _), ?_⟩
  simp only [bathLaw]
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum]
  rw [sum_law hQZ.row_sum (sum_pos (fun e _ => thermal_pos _ β J e)
    ⟨0, zero_mem_sectorZ hℓ⟩)]
  simp only [mul_one]
  exact sum_law hQX.row_sum (sum_pos (fun e _ => thermal_pos _ β J e)
    ⟨0, zero_mem_sectorX hℓ⟩) t

/-- The Kraus operators of passive storage for the time `t`: the isometry `V` into the code,
the Pauli errors with the law `bathLaw`, and the two decoders. -/
def passiveKraus (QX QZ : Matrix (Face L → ZMod 2) (Face L → ZMod 2) ℝ) (β J : ℝ) (ℓ : ℕ)
    (t : ℝ) {n : ℕ} (V : Matrix (Bits (Face L)) (Fin n) ℂ)
    (num : Fin (2 ^ Fintype.card (Face L)) ≃ Bits (Face L)) :
    Fin (Fintype.card (PauliLabel (Face L))) →
      Matrix (Fin (2 ^ Fintype.card (Face L))) (Fin n) ℂ :=
  storedKraus num ((code L).recoveredLaw decode decodeZ (bathLaw L QX QZ β J ℓ t)) V

/-- **Passive storage of six qubits.** Let two independent baths flip single qubits by `X` and by
`Z`, each at rate at most `r` and with detailed balance, let `7x < 1` for `x = exp (-2βJ)`, and
let `1 ≤ ℓ < L` with `ε = clusterBound L ℓ x < 1`. The errors start from the thermal law
conditioned on clusters of fewer than `ℓ` violated checks and on a trivial class, independent of
the stored state. Then the half diamond distance between storage for the time `t` followed by the
two decoders and ideal storage is at most `768 r t L⁴ ε / (1 - ε)`. This holds for every encoder
`V` onto the code space, here of dimension `64` by `dim_stored`, and for every numbering `num` of
the output basis. -/
theorem rectDiamondDist_passiveKraus_le {β J : ℝ} (hx : 7 * Real.exp (-(2 * β * J)) < 1) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓL : ℓ < L) (hε : clusterBound L ℓ (Real.exp (-(2 * β * J))) < 1)
    {QX QZ : Matrix (Face L → ZMod 2) (Face L → ZMod 2) ℝ} (hQX : IsGenerator QX)
    (hQZ : IsGenerator QZ)
    (hbalX : ∀ e e', thermal (code L).HZ β J e * QX e e' = thermal (code L).HZ β J e' * QX e' e)
    (hbalZ : ∀ e e', thermal (code L).HX β J e * QZ e e' = thermal (code L).HX β J e' * QZ e' e)
    {r : ℝ} (hflipX : IsSingleFlip QX r) (hflipZ : IsSingleFlip QZ r) {t : ℝ} (ht : 0 ≤ t)
    {n : ℕ} {V : Matrix (Bits (Face L)) (Fin n) ℂ}
    (hV : IsCodeIsometry (CSSCode.rowSpace (code L).HX) (CSSCode.rowSpace (code L).HZ) V)
    (num : Fin (2 ^ Fintype.card (Face L)) ≃ Bits (Face L)) :
    rectDiamondDist (passiveKraus QX QZ β J ℓ t V num) (idealKraus num V) ≤
      768 * r * t * (L : ℝ) ^ 4 * (clusterBound L ℓ (Real.exp (-(2 * β * J))) /
        (1 - clusterBound L ℓ (Real.exp (-(2 * β * J))))) := by
  obtain ⟨h0, h1⟩ := bathLaw_spec hQX hQZ β J hℓ ht
  rw [passiveKraus, (code L).rectDiamondDist_recoveredLaw decode decodeZ h0 h1 hV num]
  exact logicalFailure_le hx hℓ hℓL hε hQX hQZ hbalX hbalZ hflipX hflipZ ht

/-- **A numerical instance.** On the `10⁴` torus, with `60000` qubits, `exp (-2βJ) = 10⁻³` and
heat-bath rates at most `1`, started from the thermal law conditioned on clusters of fewer than
`9` violated checks and on a trivial class, the half diamond distance to ideal storage at time
`t` is at most `t / (5 · 10⁹)`. By `single_mem_sectorX` and `single_mem_sectorZ` the start
contains single flips. About `600` flips away from violated checks are expected up to the time
`5 · 10⁹` at which the bound reaches one; this is an estimate, not a theorem. -/
theorem heatBath_ten_rectDiamondDist_le {β J : ℝ} (hx : Real.exp (-(2 * β * J)) = 1 / 1000)
    {t : ℝ} (ht : 0 ≤ t) {n : ℕ} {V : Matrix (Bits (Face 10)) (Fin n) ℂ}
    (hV : IsCodeIsometry (CSSCode.rowSpace (code 10).HX) (CSSCode.rowSpace (code 10).HZ) V)
    (num : Fin (2 ^ Fintype.card (Face 10)) ≃ Bits (Face 10)) :
    rectDiamondDist (passiveKraus (heatBath (code 10).HZ β J 1) (heatBath (code 10).HX β J 1)
      β J 9 t V num) (idealKraus num V) ≤ t / (5 * 10 ^ 9) := by
  obtain ⟨h1, h2, h3⟩ := heatBath_spec (code 10).HZ β J zero_le_one
  obtain ⟨h4, h5, h6⟩ := heatBath_spec (code 10).HX β J zero_le_one
  refine (rectDiamondDist_passiveKraus_le (L := 10) (ℓ := 9) (by rw [hx]; norm_num) (by norm_num)
    (by norm_num) (by rw [hx]; norm_num [clusterBound]) h1 h4 h2 h5 h3 h6 ht hV num).trans ?_
  rw [hx]
  norm_num [clusterBound]
  linarith

/-- **Exponential storage time below `kT = 2J / ln 7`.** With `β = 1 / kT` the condition reads
`ln 7 < 2βJ`. Then there is a growth factor `b > 1` such that for each `δ > 0`, on every
sufficiently large torus, the half diamond distance between passive storage with the two decoders
at the end and ideal storage is at most `δ` at all times `t` with `r t ≤ b ^ L`. This holds for
all independent single-flip dynamics of the two error types with rates at most `r` and detailed
balance, with the start of `bathLaw` for `ℓ = L - 1`. -/
theorem exists_exponential_storage {β J : ℝ} (hT : Real.log 7 < 2 * β * J) :
    ∃ b : ℝ, 1 < b ∧ ∀ {δ : ℝ}, 0 < δ → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ {QX QZ : Matrix (Face L → ZMod 2) (Face L → ZMod 2) ℝ}, IsGenerator QX → IsGenerator QZ →
        (∀ e e', thermal (code L).HZ β J e * QX e e' = thermal (code L).HZ β J e' * QX e' e) →
        (∀ e e', thermal (code L).HX β J e * QZ e e' = thermal (code L).HX β J e' * QZ e' e) →
      ∀ {r : ℝ}, IsSingleFlip QX r → IsSingleFlip QZ r → ∀ {t : ℝ}, 0 ≤ t → r * t ≤ b ^ L →
      ∀ {n : ℕ} {V : Matrix (Bits (Face L)) (Fin n) ℂ},
        IsCodeIsometry (CSSCode.rowSpace (code L).HX) (CSSCode.rowSpace (code L).HZ) V →
      ∀ num : Fin (2 ^ Fintype.card (Face L)) ≃ Bits (Face L),
        rectDiamondDist (passiveKraus QX QZ β J (L - 1) t V num) (idealKraus num V) ≤ δ := by
  obtain ⟨b, hb, h⟩ := exists_exponential_memory hT
  refine ⟨b, hb, fun {δ} hδ => ?_⟩
  obtain ⟨L₀, hL₀⟩ := h hδ
  refine ⟨max 2 L₀, fun L _ hL QX QZ hQX hQZ hbalX hbalZ r hflipX hflipZ t ht hrt n V hV num => ?_⟩
  have h2 : 1 ≤ L - 1 := by have := (le_max_left _ _).trans hL; omega
  obtain ⟨h0, h1⟩ := bathLaw_spec hQX hQZ β J h2 ht
  rw [passiveKraus, (code L).rectDiamondDist_recoveredLaw decode decodeZ h0 h1 hV num]
  exact hL₀ L ((le_max_right _ _).trans hL) hQX hQZ hbalX hbalZ hflipX hflipZ ht hrt

end FourDToric

end SKEFTHawking.FaultTolerance
