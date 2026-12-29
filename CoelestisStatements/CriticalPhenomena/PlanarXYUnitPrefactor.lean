import CoelestisStatements.CriticalPhenomena.XYFreeBoxDecay

/-!
# A unit prefactor for exponential XY correlations (CP-22)

Removing the at most four bonds incident to one probed spin makes that spin
uniform and independent of its partner. Comparing the two Gibbs densities
bounds the free-box and infinite-volume off-diagonal correlations by
`1 - exp (-8 * β)`. This uniform gap absorbs a finite exponential prefactor
by reducing the decay rate. The exponential bound with a prefactor remains
an explicit input, and no low-temperature claim is made.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.CriticalPhenomena

/-- Removing one spin's bonds gives a uniform off-diagonal correlation gap. -/
theorem planarXY_box_correlation_gap {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {x y : ℤ × ℤ} (hx : x ∈ planarXYBox n) (hy : y ∈ planarXYBox n) (hxy : x ≠ y) :
    planarXYCorrelation n β x y ≤ 1 - Real.exp (-8 * β) := by
  sorry

/-- The gap is uniform in the free volume and survives its thermodynamic limit. -/
theorem planarXY_free_correlation_gap {β : ℝ} (hβ : 0 ≤ β)
    {x y : ℤ × ℤ} (hxy : x ≠ y) :
    FreeXY.freeCorrelation β x y ≤ 1 - Real.exp (-8 * β) := by
  sorry

/-- A nonzero exponential rate with finite prefactor gives a possibly smaller
positive exponential rate with unit prefactor for the free planar XY model. -/
theorem planarXY_exponential_unit_prefactor {β : ℝ} (hβ : 0 ≤ β)
    {A c : ℝ} (hA : 0 < A) (hc : 0 < c)
    (hDecay : ∀ x y : ℤ × ℤ,
      FreeXY.freeCorrelation β x y ≤ A * Real.exp (-c * planarXYRadius x y)) :
    ∃ d : ℝ, 0 < d ∧ ∀ x y : ℤ × ℤ,
      FreeXY.freeCorrelation β x y ≤ Real.exp (-d * planarXYRadius x y) := by
  sorry

end Coelestis.CriticalPhenomena
