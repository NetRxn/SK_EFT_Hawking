import SKEFTHawking.SurfaceFrameSigns

/-!
# Fixed-frame gauge uniqueness on the equatorial projective plane

Two nowhere-zero scalar chart changes identifying the same overlap family with
standard lifts would induce a chart change between those lift systems. The
equatorial obstruction forces the two deck signs to agree. The full ambient
Clifford commutant gives the same conclusion for frame-fixed matrix gauges.
-/

namespace SKEFTHawking.SurfaceNormalOrientation
open RP2PointSet SurfaceComparison PinPlusSymbol ADW.FiniteGrassmannCoframe

/-- The overlap family admits a continuous, nowhere-zero scalar change of charts
to the equatorial lift with deck sign `l`. -/
def ScalarMatch (A : S2 → S2 → RP2 → Mat) (l : Deck.Sign) : Prop :=
  ∃ s : S2 → RP2 → ℂ, (∀ i, ContinuousOn (s i) (region i)) ∧
    (∀ i p, p ∈ region i → s i p ≠ 0) ∧
    (∀ i j p, p ∈ region i → p ∈ region j → s j p • A i j p = s i p • lifts l i j p)

private theorem no_opposite_scalar_matches {A : S2 → S2 → RP2 → Mat}
    (hpos : ScalarMatch A .positive) (hneg : ScalarMatch A .negative) : False := by
  obtain ⟨s, hsc, hsn, hs⟩ := hpos
  obtain ⟨t, htc, htn, ht⟩ := hneg
  apply no_continuous_scalar_lift_exchange (fun i p ↦ t i p / s i p)
  · exact fun i ↦ (htc i).div (hsc i) (hsn i)
  · exact fun i p hp ↦ div_ne_zero (htn i p hp) (hsn i p hp)
  · intro i j p hi hj
    have hA : A i j p = (s i p / s j p) • lifts .positive i j p := by
      rw [div_eq_inv_mul, ← smul_smul, ← hs i j p hi hj,
        inv_smul_smul₀ (hsn j p hj)]
    apply smul_right_injective Mat (hsn i p hi)
    calc
      s i p • ((t j p / s j p) • lifts .positive i j p) = t j p • A i j p := by
        rw [hA, smul_smul, smul_smul]
        congr 1
        ring
      _ = t i p • lifts .negative i j p := ht i j p hi hj
      _ = s i p • ((t i p / s i p) • lifts .negative i j p) := by
        rw [div_eq_inv_mul, ← smul_smul, smul_smul, mul_inv_cancel₀ (hsn i p hi), one_smul]

/-- A continuous, nowhere-zero scalar match determines at most one deck sign. -/
theorem scalarMatch_unique {A : S2 → S2 → RP2 → Mat} {l k : Deck.Sign}
    (hl : ScalarMatch A l) (hk : ScalarMatch A k) : l = k := by
  cases l <;> cases k
  · rfl
  · exact (no_opposite_scalar_matches hl hk).elim
  · exact (no_opposite_scalar_matches hk hl).elim
  · rfl

/-- The overlap family admits a continuous, nowhere-zero matrix change of charts
to the lift with deck sign `l` that commutes with each ambient Clifford generator. -/
def FrameFixedMatch (A : S2 → S2 → RP2 → Mat) (l : Deck.Sign) : Prop :=
  ∃ G : S2 → RP2 → Mat, (∀ i, ContinuousOn (G i) (region i)) ∧
    (∀ i p, p ∈ region i → G i p ≠ 0) ∧
    (∀ i p, p ∈ region i → ∀ a, Commute (G i p) (gamma a)) ∧
    (∀ i j p, p ∈ region i → p ∈ region j → G j p * A i j p = lifts l i j p * G i p)

/-- Evaluating the scalar matrix at its `(0, 0)` entry extracts a continuous
scalar change of charts from a frame-fixed matrix change. -/
theorem FrameFixedMatch.scalarMatch {A : S2 → S2 → RP2 → Mat} {l : Deck.Sign}
    (h : FrameFixedMatch A l) : ScalarMatch A l := by
  obtain ⟨G, hc, hn, ha, he⟩ := h
  let s : S2 → RP2 → ℂ := fun i p ↦ G i p 0 0
  have hG (i p) (hp : p ∈ region i) : G i p = s i p • (1 : Mat) := by
    obtain ⟨c, h⟩ := SurfacePinReturn.gamma_central _ (ha i p hp)
    simp [s, h]
  refine ⟨s, ?_, ?_, ?_⟩
  · intro i
    exact (show Continuous (fun M : Mat ↦ M 0 0) by fun_prop).comp_continuousOn (hc i)
  · intro i p hp hs
    apply hn i p hp
    rw [hG i p hp, hs, zero_smul]
  · intro i j p hi hj
    have h := he i j p hi hj
    rwa [hG j p hj, hG i p hi, smul_mul_assoc, one_mul, mul_smul_comm, mul_one] at h

/-- A change of charts that fixes all four Clifford generators determines at most
one deck sign. -/
theorem frameFixedMatch_unique {A : S2 → S2 → RP2 → Mat} {l k : Deck.Sign}
    (hl : FrameFixedMatch A l) (hk : FrameFixedMatch A k) : l = k :=
  scalarMatch_unique hl.scalarMatch hk.scalarMatch

end SKEFTHawking.SurfaceNormalOrientation
