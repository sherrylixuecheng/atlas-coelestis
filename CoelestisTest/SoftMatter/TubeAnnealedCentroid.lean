import Coelestis.SoftMatter.TubeAnnealedCentroid

/-! Coordinate checks for the microscopic annealed tube and its MSD. -/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace Coelestis.SoftMatter

private def crossingSigns (k : ℕ) : Bool := decide (k = 0)

private theorem twoLabels : List.range 2 = [0, 1] := by decide

private def crossingState : (ℕ → Bool) × (ℕ → ℝ) :=
  (crossingSigns, fun i => i)

/-- The reversing second hop reuses the old overlap and samples a new
bond at the re-exposed end. -/
example : tubeWindowBonds 2 crossingSigns 2 = [3, 1] := by decide

example : tubeAnnealedBeads 2 2 crossingState = [-3, 0, 1] := by
  norm_num [tubeAnnealedBeads, tubeAnnealedAnchor, tubeWindowBonds, crossingSigns, crossingState,
    List.scanl_cons, twoLabels]

example : tubeAnnealedDisplacement 2 2 crossingState = -1 := by
  norm_num [tubeAnnealedDisplacement, tubeAnnealedHop, tubeWindowBonds, crossingSigns, crossingState,
    Finset.sum_range_succ, twoLabels]

example : (∫ state, tubeAnnealedDisplacement 1 1 state ^ 2 ∂tubeAnnealedStateLaw 1) = 1 / 6 := by
  have h := (tube_annealed_centroid_msd 1 1 (by decide) 1).2
  norm_num at h
  exact h

end Coelestis.SoftMatter
