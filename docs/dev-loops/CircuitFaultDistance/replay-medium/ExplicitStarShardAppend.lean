import CircuitFaultExplicitLinearStarReplay

namespace SKEFTHawking.FaultTolerance.CircuitFaultDistance

theorem checkStaticLinearStarShard_append (index : StaticStarIndex) (first second : List HubRow) :
    checkStaticLinearStarShard index (first ++ second) =
      (checkStaticLinearStarShard index first && checkStaticLinearStarShard index second) := by
  simp [checkStaticLinearStarShard, List.all_append]

theorem checkStaticLinearStarShard_of_split {index : StaticStarIndex} {rows : List HubRow} {size : Nat}
    (hfirst : checkStaticLinearStarShard index (rows.take size) = true)
    (hsecond : checkStaticLinearStarShard index (rows.drop size) = true) :
    checkStaticLinearStarShard index rows = true := by
  have h := congrArg (checkStaticLinearStarShard index) (List.take_append_drop size rows)
  simpa only [checkStaticLinearStarShard_append, hfirst, hsecond, Bool.and_self, eq_comm] using h

#print axioms checkStaticLinearStarShard_of_split

end SKEFTHawking.FaultTolerance.CircuitFaultDistance
