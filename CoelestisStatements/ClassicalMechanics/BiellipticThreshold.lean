import PhyslibAlpha.ClassicalMechanics.OrbitalMechanics.Hohmann.Optimality.Bielliptic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# When a three-impulse transfer beats the Hohmann transfer (CM-19)

Theory. Coplanar transfer between circular orbits of radii `1` and `R > 1` (normalized units).
Physlib proves two-impulse optimality of the Hohmann transfer and one numerical example
(`R = 16`, apoapsis `64`) of a cheaper three-impulse bielliptic transfer.

Main results, with `R = x²`, `x > 1`.
* `bielliptic_cost_closed`, `hohmann_cost_closed`: the absolute values open with fixed signs.
* `biparabolic_beats_hohmann_iff`: the infinite-apoapsis limit of the bielliptic cost is below
  the Hohmann cost exactly when `x³ - (1 + 2√2) x² + x + 1 > 0`.
* `exists_bielliptic_beats_hohmann`: under this inequality some bielliptic transfer with finite
  apoapsis is strictly cheaper. The root of the cubic gives `R* ≈ 11.9388`.

Proof sketch. The cost difference in the limit is
`√2 ((x² - 1) - (x - √2 + 1) √(1 + x²)) / (x √(1 + x²))`; squaring gives
`2 (√2 - 1)` times the cubic. The bielliptic cost is continuous in the reciprocal apoapsis at `0`.

Not covered: the converse for finite apoapsis (proved on paper in the hand-off notes),
apoapsis below the target radius, noncoplanar orbits, finite thrust.

Catalogue id: CM-19. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open _root_.ClassicalMechanics.HohmannOptimality
open _root_.ClassicalMechanics.HohmannOptimality.Bielliptic

/-- Infinite-apoapsis limit of the bielliptic cost in normalized units. -/
noncomputable def biparabolicCost (R : ℝ) : ℝ :=
  Real.sqrt 2 - 1 + Real.sqrt (2 / R) - 1 / Real.sqrt R

/-- The bielliptic cost with its absolute values opened. -/
theorem bielliptic_cost_closed (P : Parameters) :
    cost P = (1 - 1 / P.B) * Real.sqrt (2 * P.B / (1 + P.B)) - 1 +
      (1 + P.R / P.B) * Real.sqrt (2 * P.B / (P.R * (P.R + P.B))) - 1 / Real.sqrt P.R := by
  sorry

/-- The Hohmann cost with its absolute values opened. -/
theorem hohmann_cost_closed {R : ℝ} (hR1 : 1 < R) :
    hohmannCost R = (1 - 1 / R) * Real.sqrt (2 * R / (1 + R)) - 1 + 1 / Real.sqrt R := by
  sorry

/-- **Biparabolic threshold.** -/
theorem biparabolic_beats_hohmann_iff {x : ℝ} (hx : 1 < x) :
    biparabolicCost (x ^ 2) < hohmannCost (x ^ 2) ↔
      0 < x ^ 3 - (1 + 2 * Real.sqrt 2) * x ^ 2 + x + 1 := by
  sorry

/-- **Finite apoapsis suffices.** Above the threshold some bielliptic transfer with finite
apoapsis is strictly cheaper than the Hohmann transfer. -/
theorem exists_bielliptic_beats_hohmann {x : ℝ} (hx : 1 < x)
    (hCubic : 0 < x ^ 3 - (1 + 2 * Real.sqrt 2) * x ^ 2 + x + 1) :
    ∃ P : Parameters, P.R = x ^ 2 ∧ cost P < hohmannCost (x ^ 2) := by
  sorry

end Coelestis.ClassicalMechanics
