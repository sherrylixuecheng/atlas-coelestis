import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# NP-16 · Coulomb self-energy of the uniformly charged sphere (statement)

NP-16 (`NuclearPhysics.BohrWheelerQuadrupole`) takes the quadratic energy change of a liquid
drop in one quadrupole mode, `(2/5 E_S − 1/5 E_C) α²`, as input; `BohrWheelerSurfaceArea` derives
the surface coefficient `2/5`. This module derives the reference value of the Coulomb half,
the self-energy `E_C` of the undeformed drop, from Newton's shell theorem (AM-56,
`newton_shell_theorem`).

**Setting.** Space is `EuclideanSpace ℝ (Fin 3)` with Lebesgue measure, Gaussian units and unit
charge density; a density `ρ` multiplies every energy by `ρ²`. For a measurable region `D`,
`coulombSelfEnergy D = ½ ∫_D ∫_D 1/|x − y| dy dx` (iterated Bochner integral). The drop of
radius `R > 0` is `Metric.ball 0 R`.

* `uniformBall_potential_inside`: for `|x| < R`, `∫_{|y|<R} dy/|x − y| = 2π(R² − |x|²/3)`;
* `uniformBall_potential_outside`: for `|x| ≥ R`, it is `(4πR³/3)/|x|` (the charge acts as a
  point charge at the centre);
* `coulombSelfEnergy_ball`: `E_C = 16π²R⁵/15`;
* `coulombSelfEnergy_ball_charge`: in terms of the charge `Q = 4πR³/3`, `E_C = (3/5) Q²/R`.

**Proof sketch.** The indicator of the ball is a radial profile, so the shell theorem gives the
potential as `4π ∫₀^R r²/max(|x|, r) dr`; inside, split at `r = |x|`. The energy is a radial
integral of the inside potential, `½ · 4π ∫₀^R r² · 2π(R² − r²/3) dr`.

**Not covered.** The second-order Coulomb coefficient `−(1/5) E_C` of the volume-preserving
quadrupole deformation (stated in `BohrWheelerCoulombCoefficient`, proof owed); the joint
product-measure form of the double integral; diffuse surfaces, exchange and finite-size
corrections.

Catalogue: NP-16 (Coulomb half, reference energy). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open MeasureTheory Set Real

/-- Coulomb self-energy `½ ∫_D ∫_D 1/|x − y| dy dx` of a region `D` of unit charge density
(Gaussian units). -/
noncomputable def coulombSelfEnergy (D : Set (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  1 / 2 * ∫ x in D, ∫ y in D, 1 / ‖x - y‖

/-- **Potential inside a uniformly charged ball.** For `R > 0` and `|x| < R`,
`∫_{|y|<R} dy / |x − y| = 2π (R² − |x|²/3)`. -/
theorem uniformBall_potential_inside (R : ℝ) (hR : 0 < R) (x : EuclideanSpace ℝ (Fin 3))
    (hx : ‖x‖ < R) :
    ∫ y in Metric.ball 0 R, 1 / ‖x - y‖ = 2 * π * (R ^ 2 - ‖x‖ ^ 2 / 3) := by
  sorry

/-- **Potential outside a uniformly charged ball.** For `R > 0` and `|x| ≥ R`,
`∫_{|y|<R} dy / |x − y| = (4πR³/3) / |x|`. -/
theorem uniformBall_potential_outside (R : ℝ) (hR : 0 < R) (x : EuclideanSpace ℝ (Fin 3))
    (hx : R ≤ ‖x‖) :
    ∫ y in Metric.ball 0 R, 1 / ‖x - y‖ = 4 * π * R ^ 3 / 3 / ‖x‖ := by
  sorry

/-- **Coulomb self-energy of the uniformly charged sphere.** For `R > 0`,
`½ ∫_{|x|<R} ∫_{|y|<R} dy dx / |x − y| = 16π²R⁵/15`. -/
theorem coulombSelfEnergy_ball (R : ℝ) (hR : 0 < R) :
    coulombSelfEnergy (Metric.ball 0 R) = 16 * π ^ 2 / 15 * R ^ 5 := by
  sorry

/-- **The liquid-drop Coulomb energy `(3/5) Q²/R`.** With total charge `Q = 4πR³/3` (unit
density), `coulombSelfEnergy (ball 0 R) = (3/5) Q²/R`. -/
theorem coulombSelfEnergy_ball_charge (R : ℝ) (hR : 0 < R) :
    coulombSelfEnergy (Metric.ball 0 R) = 3 / 5 * (4 * π / 3 * R ^ 3) ^ 2 / R := by
  sorry

end Coelestis.NuclearPhysics
