import CoelestisStatements.CriticalPhenomena.XYFreeBoxDecay
import CoelestisStatements.CriticalPhenomena.PlanarXYDiamond

/-!
# CP-22 · Explicit high-temperature interval for the diamond test

Each point of the radius-2n diamond has square distance at least n.
The finite test therefore succeeds for every sufficiently large radius
when 0 < β < 1/4. This lower bound on a finite test endpoint does not
assert finiteness or identify the physical transition.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology
namespace Coelestis.CriticalPhenomena.XYFourier

theorem diamond_high_temperature_bound {β : ℝ} (hb : 0 ≤ β) (hu : 4 * β ≤ 1)
    {n m : ℕ} (hn : 0 < n) (hm : 2*n ≤ m) :
    planarXYDiamondSum m n β ≤ 8 * (n:ℝ) * (4*β)^n := by
  sorry

theorem diamond_high_temperature_interval :
    Ioo (0:ℝ) (1/4) ⊆ planarXYSubunit := by
  sorry

theorem diamond_endpoint_lower (h : BddAbove planarXYSubunit) :
    (1:ℝ)/4 ≤ sSup planarXYSubunit := by
  sorry

theorem free_exponential_regime {β : ℝ} (hb : 0 < β) (hu : β < 1/4) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y, |FreeXY.freeCorrelation β x y| ≤
      Real.exp (-c * planarXYRadius x y) := by
  sorry

end Coelestis.CriticalPhenomena.XYFourier
