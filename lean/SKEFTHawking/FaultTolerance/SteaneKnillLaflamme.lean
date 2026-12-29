import SKEFTHawking.FaultTolerance.SteaneGeneratorDistance

/-!
# Steane Knill–Laflamme identities (#217)

Each of the X and Z masks is either zero or a singleton, giving 8 × 8 = 64 labels.
The six check signs distinguish these labels even when X and Z act on different sites.
For vectors fixed by all six checks, distinct labels have orthogonal images. Equal labels
with phases `i^p` and `i^q` multiply the original inner product by `i^(q-p)`.

This verifies the inner product criterion of Knill and Laflamme (quant-ph/9604034,
Theorem 3.2) for these errors, including every physical Pauli string of weight at most one.
The criterion here does not cover arbitrary weight-two errors or construct a recovery map.
-/

set_option autoImplicit false

namespace SKEFTHawking.FaultTolerance.SteaneDistance

/-- Sites where a single seven-bit mask is set. -/
def maskSupport (w : Word) : Finset (Fin 7) :=
  Finset.univ.filter fun i ↦ w.getLsb i

/-- Decode the three parity bits in row order 120, 102, 85 into a mask. -/
def decodeSyndrome (x y z : Bool) : Word :=
  if x then (if y then (if z then 64 else 32) else (if z then 16 else 8))
  else (if y then (if z then 4 else 2) else (if z then 1 else 0))

/-- The Hamming syndrome recovers each zero or singleton mask. -/
theorem decodeSyndrome_of_weight_le_one : ∀ i : Fin 128, let w : Word := BitVec.ofFin i
    (maskSupport w).card ≤ 1 → decodeSyndrome (dot 120 w) (dot 102 w) (dot 85 w) = w := by
  decide

/-- At most one X site and at most one Z site, possibly distinct. -/
def ComponentWeightLeOne (a : Label) : Prop :=
  (maskSupport a.1).card ≤ 1 ∧ (maskSupport a.2).card ≤ 1

/-- The check signs determine both masks under the component weight bounds. -/
theorem eq_of_same_syndrome (a b : Label)
    (ha : ComponentWeightLeOne a) (hb : ComponentWeightLeOne b)
    (h : ∀ g ∈ checks, commutes g a = commutes g b) : a = b := by
  have hz : ∀ i : Fin 128, dot 0 (BitVec.ofFin i) = false := by decide
  have zero (w : Word) : dot 0 w = false := hz w.toFin
  have hx (r : Word) (hr : ((0, r) : Label) ∈ checks) : dot r a.1 = dot r b.1 := by
    have e := h _ hr
    change (dot 0 a.2 == dot r a.1) = (dot 0 b.2 == dot r b.1) at e
    rw [zero, zero] at e
    revert e
    cases dot r a.1 <;> cases dot r b.1 <;> decide
  have hy (r : Word) (hr : ((r, 0) : Label) ∈ checks) : dot r a.2 = dot r b.2 := by
    have e := h _ hr
    change (dot r a.2 == dot 0 a.1) = (dot r b.2 == dot 0 b.1) at e
    rw [zero, zero] at e
    revert e
    cases dot r a.2 <;> cases dot r b.2 <;> decide
  apply Prod.ext
  · exact (decodeSyndrome_of_weight_le_one a.1.toFin ha.1).symm.trans
      (by
        change decodeSyndrome (dot 120 a.1) (dot 102 a.1) (dot 85 a.1) = b.1
        rw [hx 120 (by rw [check_masks]; decide), hx 102 (by rw [check_masks]; decide),
          hx 85 (by rw [check_masks]; decide)]
        exact decodeSyndrome_of_weight_le_one b.1.toFin hb.1)
  · exact (decodeSyndrome_of_weight_le_one a.2.toFin ha.2).symm.trans
      (by
        change decodeSyndrome (dot 120 a.2) (dot 102 a.2) (dot 85 a.2) = b.2
        rw [hy 120 (by rw [check_masks]; decide), hy 102 (by rw [check_masks]; decide),
          hy 85 (by rw [check_masks]; decide)]
        exact decodeSyndrome_of_weight_le_one b.2.toFin hb.2)

/-- Inner product of computational-basis amplitudes, conjugate-linear on the left. -/
noncomputable def amplitudeInner (ψ φ : Word → ℂ) : ℂ := ∑ t : Word, star (ψ t) * φ t

/-- Applying the same Pauli representative to both vectors preserves their inner product. -/
theorem amplitudeInner_act (a : Label) (ψ φ : Word → ℂ) :
    amplitudeInner (act a ψ) (act a φ) = amplitudeInner ψ φ := by
  have inv : Function.Involutive (fun t : Word ↦ t ^^^ a.1) := by
    intro t
    change t ^^^ a.1 ^^^ a.1 = t
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_xor]
    cases t.getLsbD i <;> cases a.1.getLsbD i <;> rfl
  unfold amplitudeInner
  refine Fintype.sum_equiv inv.toPerm _ _ ?_
  intro t
  change star (act a ψ t) * act a φ t = star (ψ (t ^^^ a.1)) * φ (t ^^^ a.1)
  cases e : dot t a.2 <;> simp [act, e]

/-- On the code space the Gram matrix for the 64 phase-free labels is diagonal. -/
theorem knillLaflamme_componentWeight (a b : Label) (ψ φ : Word → ℂ)
    (ha : ComponentWeightLeOne a) (hb : ComponentWeightLeOne b)
    (hψ : FixedBy checks ψ) (hφ : FixedBy checks φ) :
    amplitudeInner (act a ψ) (act b φ) = if a = b then amplitudeInner ψ φ else 0 := by
  by_cases hab : a = b
  · rw [ite_eq_left hab, hab, amplitudeInner_act]
  rw [ite_eq_right hab]
  have hd : ¬ ∀ g ∈ checks, commutes g a = commutes g b :=
    fun h ↦ hab (eq_of_same_syndrome a b ha hb h)
  push Not at hd
  obtain ⟨g, hg, hn⟩ := hd
  have e := amplitudeInner_act g (act a ψ) (act b φ)
  have neg :
      -amplitudeInner (act a ψ) (act b φ) = amplitudeInner (act a ψ) (act b φ) := by
    refine Eq.trans ?_ e
    unfold amplitudeInner
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro t _
    rw [act_commutation g a ψ, act_commutation g b φ, hψ g hg, hφ g hg]
    revert hn
    cases commutes g a <;> cases commutes g b <;> simp
  exact (mul_eq_zero.mp (show (2 : ℂ) * amplitudeInner (act a ψ) (act b φ) = 0 by
    rw [two_mul]
    exact (congrArg (fun z ↦ z + amplitudeInner (act a ψ) (act b φ)) neg.symm).trans
      (neg_add_cancel _))).resolve_left (by norm_num)

/-- For equal labels the Gram coefficient is the relative phase, and otherwise it is zero. -/
theorem knillLaflamme_phased_componentWeight (p q : Fin 4) (a b : Label) (ψ φ : Word → ℂ)
    (ha : ComponentWeightLeOne a) (hb : ComponentWeightLeOne b)
    (hψ : FixedBy checks ψ) (hφ : FixedBy checks φ) :
    amplitudeInner (phasedAct (p, a) ψ) (phasedAct (q, b) φ) =
      star (Complex.I ^ p.val) * Complex.I ^ q.val * (if a = b then amplitudeInner ψ φ else 0) := by
  rw [← knillLaflamme_componentWeight a b ψ φ ha hb hψ hφ]
  unfold amplitudeInner
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [phasedAct, star_mul]
  ring

/-- The union of the two supports bounds each component support. -/
theorem componentWeightLeOne_of_weight_le_one (a : Label) (ha : weight a ≤ 1) :
    ComponentWeightLeOne a := by
  change (maskSupport a.1 ∪ maskSupport a.2).card ≤ 1 at ha
  exact ⟨(Finset.card_le_card Finset.subset_union_left).trans ha,
    (Finset.card_le_card Finset.subset_union_right).trans ha⟩

/-- Knill–Laflamme for phase lifts of encoded physical strings of weight at most one. -/
theorem knillLaflamme_pauliString_weight_le_one (p q : Fin 4) (a b : PauliString 7)
    (ψ φ : Word → ℂ)
    (ha : a.weight ≤ 1) (hb : b.weight ≤ 1)
    (hψ : FixedBy checks ψ) (hφ : FixedBy checks φ) :
    amplitudeInner (phasedAct (p, encode a) ψ) (phasedAct (q, encode b) φ) =
      star (Complex.I ^ p.val) * Complex.I ^ q.val *
        (if encode a = encode b then amplitudeInner ψ φ else 0) := by
  apply knillLaflamme_phased_componentWeight p q _ _ ψ φ _ _ hψ hφ
  · exact componentWeightLeOne_of_weight_le_one _ (by rw [weight_encode]; exact ha)
  · exact componentWeightLeOne_of_weight_le_one _ (by rw [weight_encode]; exact hb)

end SKEFTHawking.FaultTolerance.SteaneDistance
