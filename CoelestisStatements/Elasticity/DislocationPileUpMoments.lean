import CoelestisStatements.Elasticity.DislocationPileUpTip
import Mathlib.Tactic

/-!
# EA-13 · Position moments of a discrete dislocation pile-up

In the existing straight-slip-line model, a pinned leader is followed
by n mobile dislocations in glide equilibrium. Multiply the mobile
equations by the distance to the leader or its square. The leader's
weighted contribution is zero, and symmetrizing the pair interaction
gives a constant for the first weight and the sum of the two distances
for the second. These yield the first two moments of any such finite
equilibrium and a lower bound on its extent. The discrete equilibrium
itself is supplied. This does not identify the grain-size coefficient
or prove convergence to a continuum pile-up.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

/-- The first two position moments of the finite equilibrium, measured from
the pinned dislocation. The pinned term contributes zero to both sums. -/
theorem discretePileUp_position_moments {n : ℕ} (x : Fin (n + 1) → ℝ) (A τ : ℝ)
    (hPositions : StrictMono x) (hτ : 0 < τ)
    (hMobile : ∀ i : Fin (n + 1), i ≠ 0 → discretePileUpDrive x A τ i = 0) :
    (∑ i, (x i - x 0)) = A * (n : ℝ) * ((n : ℝ) + 1) / (2 * τ) ∧
      (∑ i, (x i - x 0) ^ 2) = (A * (n : ℝ) / τ) * (∑ i, (x i - x 0)) := by
  sorry

/-- The last mobile dislocation lies at distance at least `A n / τ`
from the obstacle in every ordered equilibrium with a positive mobile count. -/
theorem discretePileUp_extent_lower {n : ℕ} (x : Fin (n + 1) → ℝ) (A τ : ℝ)
    (hn : 0 < n) (hPositions : StrictMono x) (hA : 0 < A) (hτ : 0 < τ)
    (hMobile : ∀ i : Fin (n + 1), i ≠ 0 → discretePileUpDrive x A τ i = 0) :
    A * (n : ℝ) / τ ≤ x (Fin.last n) - x 0 := by
  sorry

end Coelestis.Elasticity
