import CoelestisStatements.CriticalPhenomena.PlanarXYModel

/-!
# Draft planar XY phase-transition statement (CP-22)

This uses the nearest-neighbor cosine Hamiltonian at unit coupling in free
square boxes, with independent reference angles uniform on one turn. State the
two-temperature-regime result of van Engelenburg and Lis (2023), Theorem 1,
using the square radius for the power-law bound, as in their proof. The
high-temperature estimate is stated in the same radius. The convergence of the
finite-volume two-point functions is included in the conclusion. This version
does not specify a temperature-dependent low-temperature exponent, as in the
original Fröhlich–Spencer result.
-/

open Filter
open scoped Topology

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

/-- The free-box correlation converges and changes from exponential upper
bounds to an inverse-radius lower bound at a positive, finite inverse
temperature. Draft awaiting statement review and a Lean proof. -/
theorem planarXY_bkt_transition :
    ∃ correlation : ℝ → (ℤ × ℤ) → (ℤ × ℤ) → ℝ, ∃ βc : ℝ,
      0 < βc ∧
      (∀ β : ℝ, 0 < β → ∀ x y,
        Tendsto (fun n => planarXYCorrelation n β x y) atTop (𝓝 (correlation β x y))) ∧
      (∀ β : ℝ, 0 < β → β < βc → ∃ c : ℝ, 0 < c ∧
        ∀ x y, correlation β x y ≤ Real.exp (-c * planarXYRadius x y)) ∧
      (∀ β : ℝ, βc ≤ β → ∀ x y, x ≠ y →
        1 / (8 * (planarXYRadius x y : ℝ)) ≤ correlation β x y) := by
  sorry

end Coelestis.CriticalPhenomena
