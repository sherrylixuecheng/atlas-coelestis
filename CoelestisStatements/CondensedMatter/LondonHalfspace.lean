import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# London penetration into a superconducting half-space (CD-18)

Assume the planar, static London equation B'' = B / λ² on x ≥ 0, with
λ > 0 and the field tending to zero in the bulk. The two integrating
factors give the growing and decaying modes. Bulk decay eliminates
the growing mode and the surface value fixes the other coefficient.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

open Filter Set
open scoped Topology

/-- The half-space field is uniquely determined by its surface value and bulk decay. -/
theorem london_halfspace_decay (B D : ℝ → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (hB : ∀ x ≥ 0, HasDerivAt B (D x) x)
    (hD : ∀ x ≥ 0, HasDerivAt D (B x / lam ^ 2) x)
    (hbulk : Tendsto B atTop (𝓝 0)) :
    ∀ x ≥ 0, B x = B 0 * Real.exp (-x / lam) := by
  sorry

end Coelestis.CondensedMatter
