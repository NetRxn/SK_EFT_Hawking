import SKEFTHawking.FaultTolerance.CircuitFaultDistance

/-!
# Detector overlap in minimum-cost fault patterns

A partition into groups with disjoint detector support cannot be minimum: the detector
parity must vanish in each group, and some group must flip a logical observable.
At weight four the overlap graph has two disjoint edges or is a star. Once costs through
three are excluded, checking those graph cases suffices for the weight-four lower bound.
-/

namespace SKEFTHawking.FaultTolerance.CircuitFaultDistance

theorem parity_append (left right : List Event) :
    parity (left ++ right) = (parity left).xor (parity right) := by
  induction left with
  | nil => simp [parity, Signature.xor, Nat.zero_xor]
  | cons event rest ih =>
    simp only [List.cons_append, parity, ih, Signature.xor, Nat.xor_assoc]

/-- The union of individual detector supports before cancellation. -/
def detectorSupport : List Event → Nat
  | [] => 0
  | event :: rest => event.signature.detectors ||| detectorSupport rest

private theorem detectorSupport_bit_iff (events : List Event) (i : Nat) :
    (detectorSupport events).testBit i = true ↔
      ∃ event ∈ events, event.signature.detectors.testBit i = true := by
  induction events with
  | nil => simp [detectorSupport]
  | cons event rest ih =>
    simp only [detectorSupport, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨other, hmem, hbit⟩)
      · exact ⟨event, Or.inl rfl, h⟩
      · exact ⟨other, Or.inr hmem, hbit⟩
    · rintro ⟨other, rfl | hmem, hbit⟩
      · exact Or.inl hbit
      · exact Or.inr ⟨other, hmem, hbit⟩

private theorem detectorSupport_of_parity_bit (events : List Event) (i : Nat)
    (h : (parity events).detectors.testBit i = true) :
    (detectorSupport events).testBit i = true := by
  induction events with
  | nil => simp [parity] at h
  | cons event rest ih =>
    simp only [parity, Signature.xor, Nat.testBit_xor] at h
    simp only [detectorSupport, Nat.testBit_or, Bool.or_eq_true]
    cases hbit : event.signature.detectors.testBit i
    · exact Or.inr (ih (by simpa [hbit] using h))
    · exact Or.inl rfl

private theorem disjoint_detector_parities {left right : List Event}
    (hdisjoint : detectorSupport left &&& detectorSupport right = 0)
    (hzero : (parity (left ++ right)).detectors = 0) :
    (parity left).detectors = 0 ∧ (parity right).detectors = 0 := by
  suffices hb : ∀ i : Nat, (parity left).detectors.testBit i = false ∧
      (parity right).detectors.testBit i = false by
    exact ⟨Nat.eq_of_testBit_eq fun i => (hb i).1.trans (Nat.zero_testBit i).symm,
      Nat.eq_of_testBit_eq fun i => (hb i).2.trans (Nat.zero_testBit i).symm⟩
  intro i
  have hx := congrArg (fun mask : Nat => mask.testBit i) hzero
  have ha := congrArg (fun mask : Nat => mask.testBit i) hdisjoint
  simp only [parity_append, Signature.xor, Nat.testBit_xor, Nat.zero_testBit] at hx
  simp only [Nat.testBit_and, Nat.zero_testBit] at ha
  cases hleft : (parity left).detectors.testBit i
  · exact ⟨rfl, by simpa [hleft] using hx⟩
  · have hright : (parity right).detectors.testBit i = true := by simpa [hleft] using hx
    rw [detectorSupport_of_parity_bit left i hleft,
      detectorSupport_of_parity_bit right i hright] at ha
    contradiction

private theorem admissible_sublist {contract : Contract} {a b : List Event}
    (h : Admissible contract b) (hsub : a.Sublist b) : Admissible contract a :=
  ⟨fun event hmem => h.1 event (hsub.subset hmem), h.2.sublist (hsub.map _)⟩

/-- A disjoint detector-support partition yields a strictly cheaper logical fault. -/
theorem cheaper_of_disjoint_partition {contract : Contract} {witness left right : List Event}
    (hlogical : LogicalFault contract witness) (hperm : witness.Perm (left ++ right))
    (hleft : left ≠ []) (hright : right ≠ [])
    (hdisjoint : detectorSupport left &&& detectorSupport right = 0) :
    (LogicalFault contract left ∧ left.length < witness.length) ∨
      (LogicalFault contract right ∧ right.length < witness.length) := by
  have hadmitted : Admissible contract (left ++ right) :=
    ⟨fun event hmem => hlogical.1.1 event (hperm.mem_iff.mpr hmem),
      (hperm.map _).nodup_iff.mp hlogical.1.2⟩
  have hzero := hlogical.2.1
  rw [parity_perm hperm] at hzero
  obtain ⟨hzleft, hzright⟩ := disjoint_detector_parities hdisjoint hzero
  have hobs := hlogical.2.2
  simp only [parity_perm hperm, parity_append, Signature.xor] at hobs
  have hlen := hperm.length_eq
  rw [List.length_append] at hlen
  have hlpos := List.length_pos_iff.mpr hleft
  have hrpos := List.length_pos_iff.mpr hright
  by_cases hleftobs : (parity left).observables = 0
  · rw [hleftobs, Nat.zero_xor] at hobs
    exact Or.inr ⟨⟨admissible_sublist hadmitted (List.sublist_append_right _ _), hzright, hobs⟩,
      by omega⟩
  · exact Or.inl ⟨⟨admissible_sublist hadmitted (List.sublist_append_left _ _), hzleft, hleftobs⟩,
      by omega⟩

/-- Two fault events are adjacent when at least one detector is flipped by both. -/
def overlaps (a b : Event) : Bool :=
  decide (a.signature.detectors &&& b.signature.detectors ≠ 0)

private theorem cut_has_edge {contract : Contract} {witness left right : List Event}
    (hlogical : LogicalFault contract witness)
    (hmin : ∀ other, LogicalFault contract other → witness.length ≤ other.length)
    (hperm : witness.Perm (left ++ right)) (hleft : left ≠ []) (hright : right ≠ []) :
    left.any (fun a => right.any (overlaps a)) = true := by
  by_cases hedge : left.any (fun a => right.any (overlaps a)) = true
  · exact hedge
  have hsep : detectorSupport left &&& detectorSupport right = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.zero_testBit]
    cases ha : (detectorSupport left).testBit i
    · rfl
    cases hb : (detectorSupport right).testBit i
    · rfl
    obtain ⟨a, hamem, habit⟩ := (detectorSupport_bit_iff left i).mp ha
    obtain ⟨b, hbmem, hbbit⟩ := (detectorSupport_bit_iff right i).mp hb
    have hover : overlaps a b = true := by
      apply decide_eq_true
      intro hzero
      have hz := congrArg (fun mask : Nat => mask.testBit i) hzero
      simp [Nat.testBit_and, habit, hbbit] at hz
    exact False.elim (hedge (List.any_eq_true.mpr
      ⟨a, hamem, List.any_eq_true.mpr ⟨b, hbmem, hover⟩⟩))
  rcases cheaper_of_disjoint_partition hlogical hperm hleft hright hsep with
      ⟨hlog, hcost⟩ | ⟨hlog, hcost⟩
  · exact False.elim ((Nat.not_lt_of_ge (hmin _ hlog)) hcost)
  · exact False.elim ((Nat.not_lt_of_ge (hmin _ hlog)) hcost)

/-- Edges of the simple graph on four positions in a fault receipt. -/
structure FourVertexGraph where
  ab : Bool
  ac : Bool
  ad : Bool
  bc : Bool
  bd : Bool
  cd : Bool

namespace FourVertexGraph

def ofEvents (a b c d : Event) : FourVertexGraph :=
  ⟨overlaps a b, overlaps a c, overlaps a d, overlaps b c, overlaps b d, overlaps c d⟩

/-- The four singleton cuts and the three pair cuts each have a crossing edge. -/
def allCuts (g : FourVertexGraph) : Bool :=
  (g.ab || g.ac || g.ad) && (g.ab || g.bc || g.bd) &&
    (g.ac || g.bc || g.cd) && (g.ad || g.bd || g.cd) &&
    (g.ac || g.ad || g.bc || g.bd) && (g.ab || g.ad || g.bc || g.cd) &&
    (g.ab || g.ac || g.bd || g.cd)

/-- A matching of size two covers all four vertices. -/
def hasMatching (g : FourVertexGraph) : Bool :=
  (g.ab && g.cd) || (g.ac && g.bd) || (g.ad && g.bc)

/-- Exactly three edges, all incident to one center. -/
def isStar (g : FourVertexGraph) : Bool :=
  (g.ab && g.ac && g.ad && !g.bc && !g.bd && !g.cd) ||
    (g.ab && g.bc && g.bd && !g.ac && !g.ad && !g.cd) ||
    (g.ac && g.bc && g.cd && !g.ab && !g.ad && !g.bd) ||
    (g.ad && g.bd && g.cd && !g.ab && !g.ac && !g.bc)

theorem matching_or_star_of_allCuts (g : FourVertexGraph) (h : g.allCuts = true) :
    (g.hasMatching || g.isStar) = true := by
  have exhaustive : ∀ ab ac ad bc bd cd : Bool,
      (⟨ab, ac, ad, bc, bd, cd⟩ : FourVertexGraph).allCuts = true →
        ((⟨ab, ac, ad, bc, bd, cd⟩ : FourVertexGraph).hasMatching ||
          (⟨ab, ac, ad, bc, bd, cd⟩ : FourVertexGraph).isStar) = true := by
    decide
  exact exhaustive g.ab g.ac g.ad g.bc g.bd g.cd h

end FourVertexGraph

private theorem overlaps_comm (a b : Event) : overlaps a b = overlaps b a := by
  unfold overlaps
  rw [Nat.and_comm]

/-- Every cut of the detector-overlap graph of a minimum four-event fault has an edge. -/
theorem minimum_four_allCuts {contract : Contract} {a b c d : Event}
    (hfault : LogicalFault contract [a, b, c, d])
    (hmin : ∀ other, LogicalFault contract other → 4 ≤ other.length) :
    (FourVertexGraph.ofEvents a b c d).allCuts = true := by
  have cut (left right : List Event) (hp : [a, b, c, d].Perm (left ++ right))
      (hl : left ≠ []) (hr : right ≠ []) :
      left.any (fun event => right.any (overlaps event)) = true :=
    cut_has_edge hfault hmin hp hl hr
  have ha := cut [a] [b, c, d] List.Perm.rfl (by simp) (by simp)
  have hb := cut [b] [a, c, d] (List.perm_middle (l₁ := [a])) (by simp) (by simp)
  have hc := cut [c] [a, b, d] (List.perm_middle (l₁ := [a, b])) (by simp) (by simp)
  have hd := cut [d] [a, b, c] (List.perm_middle (l₁ := [a, b, c])) (by simp) (by simp)
  have hab := cut [a, b] [c, d] List.Perm.rfl (by simp) (by simp)
  have hac := cut [a, c] [b, d] ((List.perm_middle (l₁ := [b])).cons a) (by simp) (by simp)
  have had := cut [a, d] [b, c] ((List.perm_middle (l₁ := [b, c])).cons a) (by simp) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false, overlaps_comm b a, overlaps_comm c a,
    overlaps_comm c b, overlaps_comm d a, overlaps_comm d b, overlaps_comm d c, Bool.or_assoc]
    at ha hb hc hd hab hac had
  simp only [FourVertexGraph.ofEvents, FourVertexGraph.allCuts, Bool.or_assoc,
    ha, hb, hc, hd, hab, hac, had, Bool.and_self]

/-- A weight-four logical fault under a bound excluding all cheaper faults has a matching or star. -/
theorem minimum_four_matching_or_star {contract : Contract} {a b c d : Event}
    (hfault : LogicalFault contract [a, b, c, d])
    (hmin : ∀ other, LogicalFault contract other → 4 ≤ other.length) :
    ((FourVertexGraph.ofEvents a b c d).hasMatching ||
      (FourVertexGraph.ofEvents a b c d).isStar) = true :=
  FourVertexGraph.matching_or_star_of_allCuts _ (minimum_four_allCuts hfault hmin)

/-- Once costs through three are excluded, only matching and star cases need a weight-four check. -/
theorem excludesThrough_four_iff {contract : Contract}
    (hthree : excludesThrough contract 3 = true) :
    excludesThrough contract 4 = true ↔
      ∀ a b c d, ((FourVertexGraph.ofEvents a b c d).hasMatching ||
        (FourVertexGraph.ofEvents a b c d).isStar) = true →
          ¬ LogicalFault contract [a, b, c, d] := by
  rw [excludesThrough_iff] at hthree ⊢
  constructor
  · intro hexcludes a b c d _
    exact hexcludes [a, b, c, d] (Nat.le_refl 4)
  · intro hexcludes witness hcost hlogical
    have hmin (other : List Event) (hfault : LogicalFault contract other) :
        4 ≤ other.length := by
      by_cases hshort : other.length ≤ 3
      · exact False.elim (hthree other hshort hfault)
      · omega
    have hlength : witness.length = 4 := Nat.le_antisymm hcost (hmin witness hlogical)
    obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : Event, witness = [a, b, c, d] := by
      obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩ := witness <;> simp_all
    exact hexcludes a b c d (minimum_four_matching_or_star hlogical hmin) hlogical

namespace Calibration

private def fixtureEvent (position detectors observables : Nat) : Event :=
  ⟨⟨⟨position, 0⟩, 0⟩, ⟨detectors, observables⟩⟩

private def fourEventFixture (a b c d : Nat) : Contract where
  events := [fixtureEvent 0 a 1, fixtureEvent 1 b 0, fixtureEvent 2 c 0, fixtureEvent 3 d 0]
  uniqueSources := by
    change ([⟨⟨0, 0⟩, 0⟩, ⟨⟨1, 0⟩, 0⟩, ⟨⟨2, 0⟩, 0⟩, ⟨⟨3, 0⟩, 0⟩] : List Source).Nodup
    decide

private def fixtureGraph (a b c d : Nat) : FourVertexGraph :=
  FourVertexGraph.ofEvents
    (fixtureEvent 0 a 1) (fixtureEvent 1 b 0) (fixtureEvent 2 c 0) (fixtureEvent 3 d 0)

theorem matching_control :
    ExactDistance (fourEventFixture 3 6 12 9) 4 ∧
      (fixtureGraph 3 6 12 9).hasMatching = true ∧ (fixtureGraph 3 6 12 9).isStar = false :=
  ⟨checkDistance_sound (witness := (fourEventFixture 3 6 12 9).events) (by decide), by decide⟩

theorem star_control :
    ExactDistance (fourEventFixture 7 1 2 4) 4 ∧
      (fixtureGraph 7 1 2 4).hasMatching = false ∧ (fixtureGraph 7 1 2 4).isStar = true :=
  ⟨checkDistance_sound (witness := (fourEventFixture 7 1 2 4).events) (by decide), by decide⟩

theorem disconnected_nonminimum_control :
    let fixture := fourEventFixture 1 1 2 2
    replay fixture fixture.events = true ∧ (fixtureGraph 1 1 2 2).allCuts = false ∧
      ExactDistance fixture 2 :=
  ⟨by decide, by decide, checkDistance_sound (witness := [fixtureEvent 0 1 1, fixtureEvent 1 1 0])
    (by decide)⟩

end Calibration

end SKEFTHawking.FaultTolerance.CircuitFaultDistance
