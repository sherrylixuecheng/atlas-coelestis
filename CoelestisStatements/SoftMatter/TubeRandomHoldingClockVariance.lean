import CoelestisStatements.SoftMatter.TubeRandomHoldingClock
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance

/-!
# PS-11 · Second moment and variance of the random holding clock

The independent fair-coin path and product holding clock are those of PS-83.
Assume the holds are almost surely finite with a square-integrable real
duration, and assume square integrability of the actual real step count.
For a fixed finite exit path the physical duration is the sum of the holds
through the absorbing step. Integrating its conditional second moment gives
the step-count second moment times the squared holding mean, plus the mean
step count times the holding variance. Centering gives the corresponding
variance decomposition. The discrete second moment is an input, independent
of how it is computed. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Coelestis.SoftMatter

/-- The actual product-space clock is square integrable, with its second moment
equal to the count second moment scaled by the squared holding mean plus the
holding variance times the mean count. -/
theorem tube_coin_physical_exit_second_moment (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν]
    (hFinite : ∀ᵐ t ∂ν, t < ∞) (hHold : MemLp ENNReal.toReal 2 ν)
    (m i : ℕ) (hm : 0 < m) (hi : i ≤ m)
    (hCount : MemLp (fun path ↦ (tubeCoinExit m i path).toReal) 2 tubeCoinPathMeasure) :
    MemLp (fun state ↦ (tubeCoinPhysicalExit m i state).toReal) 2 (tubeCoinClockMeasure ν) ∧
      (∫ state, (tubeCoinPhysicalExit m i state).toReal ^ 2 ∂tubeCoinClockMeasure ν) =
        (∫ t, t.toReal ∂ν) ^ 2 * (∫ path, (tubeCoinExit m i path).toReal ^ 2 ∂tubeCoinPathMeasure) +
          variance ENNReal.toReal ν * ((i : ℝ) * ((m : ℝ) - i)) := by
  sorry

/-- Independent randomness of the holding times adds the holding variance
times the mean exit count to the rescaled step-count variance. -/
theorem tube_coin_physical_exit_variance (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν]
    (hFinite : ∀ᵐ t ∂ν, t < ∞) (hHold : MemLp ENNReal.toReal 2 ν)
    (m i : ℕ) (hm : 0 < m) (hi : i ≤ m)
    (hCount : MemLp (fun path ↦ (tubeCoinExit m i path).toReal) 2 tubeCoinPathMeasure) :
    variance (fun state ↦ (tubeCoinPhysicalExit m i state).toReal) (tubeCoinClockMeasure ν) =
      (∫ t, t.toReal ∂ν) ^ 2 * variance (fun path ↦ (tubeCoinExit m i path).toReal)
        tubeCoinPathMeasure + variance ENNReal.toReal ν * ((i : ℝ) * ((m : ℝ) - i)) := by
  sorry

end Coelestis.SoftMatter
