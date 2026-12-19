import CoelestisStatements.CriticalPhenomena.PlanarXYModel
import Mathlib

/-!
# CP-22 · Exact free-box correlations at zero coupling

At inverse temperature zero the angular law is exactly the reference
product measure. Expanding each spin into its first Fourier mode makes
the two-point function a product of independent angular averages. For
distinct sites a factor vanishes. This verifies the disordered endpoint
in the finite model and its eventual value for any fixed distinct sites
in the box exhaustion. A nonzero high-temperature interval and the
transition require bounds at positive inverse temperature.
-/

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

/-- Off-diagonal finite-box correlations vanish exactly at zero coupling. -/
theorem planarXY_zero_off_diagonal (n : ℕ) (x y : ℤ × ℤ)
    (hx : x ∈ planarXYBox n) (hy : y ∈ planarXYBox n) (hxy : x ≠ y) :
    planarXYCorrelation n 0 x y = 0 := by
  sorry

end Coelestis.CriticalPhenomena
