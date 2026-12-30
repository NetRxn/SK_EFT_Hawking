import SKEFTHawking.FaultTolerance.CircuitFaultSpatialSource

/-!
# Weight-five readouts from the positional source witness

The final measurement at instruction 343 supplies thirty occurrences starting
at index 45930 in each #824 inventory. The #249 weight-five patterns use three
signed seed orbits in total. We check their sums and positions in the final
thirty packed indices. Linking them to the schedule requires the occurrence,
slot and pool equalities plus successful packed replay and source checking.
-/

namespace SKEFTHawking.FaultTolerance.CircuitFaultDistance.Spatial.Readout

/-- Final measurement target group, positional slot and signed spatial row. -/
abbrev Point := Nat × Nat × Signature

def fault (basis : Basis) (q : Nat) : SourceOccurrence :=
  ⟨⟨⟨343, q⟩, 0⟩, .readoutFlip basis q⟩

def chosen (schedule : List ExpandedInstruction) (basis : Basis) (p : Point) : Event :=
  let f := fault basis p.1
  ⟨f.source, (forwardSignature schedule f).getD ⟨0, 0⟩⟩

/-- Bind the records to the same inputs used for the lower bound. -/
def Linked (schedule : List ExpandedInstruction) (pool : List Signature)
    (chunks : List (Nat × Nat)) (basis : Basis) (ps : List Point) : Prop :=
  ∀ p ∈ ps, (sourceOccurrences schedule)[45930 + p.1]? = some (fault basis p.1) ∧
    (sourceSlots chunks)[45930 + p.1]? = some p.2.1 ∧ pool[p.2.1]? = some p.2.2

def Valid (ps : List Point) (mask : Nat) : Prop :=
  ps.length = 5 ∧ (ps.map Prod.fst).Nodup ∧ mask ≠ 0 ∧
    signedSum (ps.map fun p ↦ p.2.2) = ⟨0, mask⟩

private theorem parity_spatial (w : List Event) :
    relabelSignature (parity w) = signedSum (w.map fun e ↦ relabelSignature e.signature) := by
  induction w with
  | nil => simp [relabelSignature, parity, signedSum, relabel_zero]
  | cons e w ih =>
    change relabelSignature (e.signature.xor (parity w)) =
      (relabelSignature e.signature).xor (signedSum (w.map fun x ↦ relabelSignature x.signature))
    rw [← ih]
    simp only [Signature.xor, relabelSignature, relabel_xor]

/-- A linked selection supplies the length and replay premises of the distance theorem. -/
theorem replay_of_linked {schedule : List ExpandedInstruction} {pool rows : List Signature}
    {chunks : List (Nat × Nat)} {basis : Basis} {ps : List Point} {mask : Nat}
    (packed : packedSourceSignatures schedule = some rows)
    (checked : checkSourceFrom pool.toArray rows.toArray 0 chunks = true)
    (linked : Linked schedule pool chunks basis ps) (valid : Valid ps mask) :
    (ps.map (chosen schedule basis)).length = 5 ∧
    replay (sourceContract schedule fun f ↦ (forwardSignature schedule f).getD ⟨0, 0⟩)
      (ps.map (chosen schedule basis)) = true := by
  obtain ⟨hlen, hd, hn, hs⟩ := valid
  have mapped : (ps.map (chosen schedule basis)).map (fun e ↦ relabelSignature e.signature) =
      ps.map (fun p ↦ p.2.2) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro p hp
    obtain ⟨hf, hj, he⟩ := linked p hp
    obtain ⟨row, hr, j, _, hslot, hpool⟩ := sourceSlot_forward packed checked hf
    rw [hj] at hslot
    cases Option.some.inj hslot
    rw [he] at hpool
    simpa only [Function.comp_apply, chosen, hr, Option.getD_some] using (Option.some.inj hpool).symm
  have hpar := parity_spatial (ps.map (chosen schedule basis))
  rw [mapped, hs] at hpar
  refine ⟨by simpa using hlen, decide_eq_true ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · intro event he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact mem_sourceContract_iff.mpr ⟨_, List.mem_of_getElem? (linked p hp).1, rfl⟩
  · let loc : Nat → Location := fun q ↦ ⟨343, q⟩
    have hi : Function.Injective loc := fun _ _ h ↦ congrArg Location.targetGroup h
    have hm : ((ps.map Prod.fst).map loc).Nodup :=
      List.Pairwise.map loc (fun _ _ ne h ↦ ne (hi h)) hd
    simpa only [List.map_map, Function.comp_def, chosen, fault, loc] using hm
  · exact relabel_injective ((congrArg Signature.detectors hpar).trans relabel_zero.symm)
  · exact fun hz ↦ hn ((congrArg Signature.observables hpar).symm.trans hz)

-- Low target group first, extracted from the last 30 slots of each #833 payload.
def tailX : Nat := 0xdf237bedf0f7c2df1f7bddef37c1df1b7c5deef7c0deff7c4deeb7cedf4f7c9df5f7cddf4b7d1df5b7ccdf2f7d0df577d4df2b7cf
def tailZ : Nat := 0xdc176fbdc036ffdc136fadbe76fedc0f702dbe36fddbf3701dbdf5c2d71f5bdd6f35c1d71b5c5d72b5c0d6ff5c4d7275c8d6fb5c3

def pointsX : List Point :=
  [(15, 0), (18, 6), (21, 12), (24, 3), (27, 9)].map fun (q, t) ↦
    (q, 1 + 15 * 951 + t, Nat.repeat stepX t ⟨0x33a00000000000 <<< 690, 58⟩)

def pointsZ : List Point :=
  [(1, 917, 2), (6, 917, 4), (7, 917, 14), (21, 938, 12), (27, 938, 9)].map fun (q, i, t) ↦
    let a : Signature := if i = 917 then ⟨0x2e600000000000 <<< 690, 9⟩
      else ⟨0x4c200000000000 <<< 690, 0⟩
    (q, 1 + 15 * i + t, Nat.repeat stepZ t a)

theorem readoutX : Valid pointsX 224 ∧
    pointsX.all (fun p ↦ sourceSlot tailX p.1 == p.2.1) = true := by
  unfold Valid
  decide +kernel

theorem readoutZ : Valid pointsZ 210 ∧
    pointsZ.all (fun p ↦ sourceSlot tailZ p.1 == p.2.1) = true := by
  unfold Valid
  decide +kernel

end SKEFTHawking.FaultTolerance.CircuitFaultDistance.Spatial.Readout
