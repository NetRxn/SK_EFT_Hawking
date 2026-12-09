import MediumZExplicitStarData
import Mathlib.Tactic.IntervalCases

open SKEFTHawking.FaultTolerance.CircuitFaultDistance
open MediumZStaticLinearStar

theorem assembleZStarCertificate
    (chunk00 : checkStaticLinearStarShard buckets (explicitStarHubChunk buckets 30 0) = true)
    (chunk01 : checkStaticLinearStarShard buckets (explicitStarHubChunk buckets 30 1) = true)
    (chunk02 : checkStaticLinearStarShard buckets (explicitStarHubChunk buckets 30 2) = true)
    (chunk03 : checkStaticLinearStarShard buckets (explicitStarHubChunk buckets 30 3) = true)
    (chunk04 : checkStaticLinearStarShard buckets (explicitStarHubChunk buckets 30 4) = true)
    (chunk05 : checkStaticLinearStarShard buckets (explicitStarHubChunk buckets 30 5) = true)
    (chunk06 : checkStaticLinearStarShard buckets (explicitStarHubChunk buckets 30 6) = true)
    (chunk07 : checkStaticLinearStarShard buckets (explicitStarHubChunk buckets 30 7) = true)
    (chunk08 : checkStaticLinearStarShard buckets (explicitStarHubChunk buckets 30 8) = true)
    (chunk09 : checkStaticLinearStarShard buckets (explicitStarHubChunk buckets 30 9) = true)
    (chunk10 : checkStaticLinearStarShard buckets (explicitStarHubChunk buckets 30 10) = true)
    (chunk11 : checkStaticLinearStarShard buckets (explicitStarHubChunk buckets 30 11) = true)
    (chunk12 : checkStaticLinearStarShard buckets (explicitStarHubChunk buckets 30 12) = true)
    (chunk13 : checkStaticLinearStarShard buckets (explicitStarHubChunk buckets 30 13) = true)
    (chunk14 : checkStaticLinearStarShard buckets (explicitStarHubChunk buckets 30 14) = true)
    (chunk15 : checkStaticLinearStarShard buckets (explicitStarHubChunk buckets 30 15) = true)
    (chunk16 : checkStaticLinearStarShard buckets (explicitStarHubChunk buckets 30 16) = true)
    (chunk17 : checkStaticLinearStarShard buckets (explicitStarHubChunk buckets 30 17) = true)
    (chunk18 : checkStaticLinearStarShard buckets (explicitStarHubChunk buckets 30 18) = true)
    (chunk19 : checkStaticLinearStarShard buckets (explicitStarHubChunk buckets 30 19) = true)
    (chunk20 : checkStaticLinearStarShard buckets (explicitStarHubChunk buckets 30 20) = true)
    (chunk21 : checkStaticLinearStarShard buckets (explicitStarHubChunk buckets 30 21) = true)
    (chunk22 : checkStaticLinearStarShard buckets (explicitStarHubChunk buckets 30 22) = true)
    (chunk23 : checkStaticLinearStarShard buckets (explicitStarHubChunk buckets 30 23) = true)
    (chunk24 : checkStaticLinearStarShard buckets (explicitStarHubChunk buckets 30 24) = true)
    (chunk25 : checkStaticLinearStarShard buckets (explicitStarHubChunk buckets 30 25) = true)
    (chunk26 : checkStaticLinearStarShard buckets (explicitStarHubChunk buckets 30 26) = true)
    (chunk27 : checkStaticLinearStarShard buckets (explicitStarHubChunk buckets 30 27) = true)
    (chunk28 : checkStaticLinearStarShard buckets (explicitStarHubChunk buckets 30 28) = true)
    (chunk29 : checkStaticLinearStarShard buckets (explicitStarHubChunk buckets 30 29) = true)
    (chunk30 : checkStaticLinearStarShard buckets (explicitStarHubChunk buckets 30 30) = true)
    (chunk31 : checkStaticLinearStarShard buckets (explicitStarHubChunk buckets 30 31) = true)
    (chunk32 : checkStaticLinearStarShard buckets (explicitStarHubChunk buckets 30 32) = true)
    (chunk33 : checkStaticLinearStarShard buckets (explicitStarHubChunk buckets 30 33) = true)
    (chunk34 : checkStaticLinearStarShard buckets (explicitStarHubChunk buckets 30 34) = true)
    (anchors : checkStaticStarAnchors buckets = true) : checkStarSignatures (indexedStarPool buckets) = true := by
  refine checkStarSignatures_of_explicitStarChunks (size := 30) (count := 35)
    (by decide) (by decide +kernel) anchors ?_
  intro block hblock
  interval_cases block
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04
  · exact chunk05
  · exact chunk06
  · exact chunk07
  · exact chunk08
  · exact chunk09
  · exact chunk10
  · exact chunk11
  · exact chunk12
  · exact chunk13
  · exact chunk14
  · exact chunk15
  · exact chunk16
  · exact chunk17
  · exact chunk18
  · exact chunk19
  · exact chunk20
  · exact chunk21
  · exact chunk22
  · exact chunk23
  · exact chunk24
  · exact chunk25
  · exact chunk26
  · exact chunk27
  · exact chunk28
  · exact chunk29
  · exact chunk30
  · exact chunk31
  · exact chunk32
  · exact chunk33
  · exact chunk34

#print axioms assembleZStarCertificate
