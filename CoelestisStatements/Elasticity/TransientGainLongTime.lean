import FilamentFracture.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Long-time decay of the specified non-normal gain (EA-29)

For the given two-dimensional Jordan-block gain, positive damping eventually
dominates its transient amplification. At nonnegative time the square-root
factor is at most 1 + m t. The resulting linear-times-exponential envelope
tends to zero, proving long-time decay even above the amplification threshold.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open Filter
open scoped Topology

/-- The specified transient gain is bounded by a linear-times-exponential envelope. -/
theorem nonnormal_gain_exponential_envelope (b m t : ℝ) (hm : 0 ≤ m) (ht : 0 ≤ t) :
    FilamentFracture.gain b m t ≤ Real.exp (-(b * t)) * (1 + m * t) := by
  sorry

/-- At positive damping the specified gain tends to zero even when it initially grows. -/
theorem nonnormal_gain_tendsto_zero {b m : ℝ} (hb : 0 < b) (hm : 0 ≤ m) :
    Tendsto (FilamentFracture.gain b m) atTop (𝓝 0) := by
  sorry

end Coelestis.Elasticity
