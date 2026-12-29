import Coelestis.CriticalPhenomena.HarrisSquareCrossingBound

/-! An explicit open source bond yields an ordinary square crossing at scale one.
The ordinary length-zero square also admits the empty walk in every configuration. -/

set_option autoImplicit false

open SimpleGraph Combinatorics.Grid Set

namespace Coelestis.CriticalPhenomena

example : (fun _ ↦ true) ∈ harrisOpenRectangleCrossing 1 1 := by
  apply harris_selfDualRectangleCrossing_subset_square 1
  simp [rectLRCrossing_one_eq]

example (ω : HarrisConfig) : ω ∈ harrisOpenRectangleCrossing 0 0 :=
  ⟨(0, 0), ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, rfl,
    (0, 0), ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, rfl, ⟨Walk.nil⟩⟩

end Coelestis.CriticalPhenomena
