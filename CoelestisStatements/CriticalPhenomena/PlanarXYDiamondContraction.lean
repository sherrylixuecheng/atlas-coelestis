import CoelestisStatements.CriticalPhenomena.PlanarXYFreeLimit
import CoelestisStatements.CriticalPhenomena.PlanarXYDiamond
import CoelestisStatements.CriticalPhenomena.SimonLiebDecay

/-!
# Free-box diamond contraction for planar XY (CP-22)

A subunit sum of free-box correlations over the diamond boundary gives
exponential decay if the free infinite-volume correlation satisfies the
translated Lieb–Rivasseau cut inequality with these weights. The cutoff
uses the Manhattan distance and the final bound uses the square radius.

The cut inequality is an explicit hypothesis. A proof of it for these
weights, finiteness of the endpoint, spatial comparison inequalities and
low-temperature power-law decay are separate steps.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

/-- A strict finite-volume diamond test and a translated cut inequality
give uniform exponential decay, with a finite prefactor. -/
theorem planarXY_exponential_of_diamond_cut
    {β : ℝ} (hβ : 0 ≤ β) {n m : ℕ} (hn : 0 < n) (hm : 2 * n ≤ m)
    (hSubunit : planarXYDiamondSum m n β < 1)
    (hCut : ∀ x y : ℤ × ℤ,
      2 * n < (x.1 - y.1).natAbs + (x.2 - y.2).natAbs →
      FreeXY.freeCorrelation β x y ≤ ∑ z ∈ planarXYDiamond n,
        planarXYCorrelation m β (0, 0) z * FreeXY.freeCorrelation β (x + z) y) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ x y : ℤ × ℤ,
      FreeXY.freeCorrelation β x y ≤ A * Real.exp (-c * planarXYRadius x y) := by
  sorry

end Coelestis.CriticalPhenomena
