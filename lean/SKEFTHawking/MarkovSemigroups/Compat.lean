/-
Compatibility lemmas for the port of `markov-semigroups` (Apache-2.0,
Copyright (c) 2026 Michael R. Douglas) from Mathlib v4.30.0 to v4.36.0.
-/
import Mathlib

namespace SKEFTHawking.MarkovSemigroups

open MeasureTheory

/-- In Mathlib v4.36.0 the pushforward of a probability measure is a probability
measure by instance, with no measurability hypothesis. This keeps the v4.30.0
spelling used throughout the ported files. -/
theorem Measure.isProbabilityMeasure_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (_hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) :=
  inferInstance

end SKEFTHawking.MarkovSemigroups
