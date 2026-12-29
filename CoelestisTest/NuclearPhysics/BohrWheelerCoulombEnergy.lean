import Coelestis.NuclearPhysics.BohrWheelerCoulombEnergy

/-!
# Tests for NP-16 · Coulomb self-energy of the uniformly charged sphere

1. **Non-vacuity**: the centre `x = 0` lies inside the unit ball; the point `2e₁` lies outside.
2. **Known answer (centre)**: the potential at the centre of a ball of radius `R` is `2πR²`
   (`= (3/2) Q/R` with `Q = 4πR³/3`).
3. **Known answer (far field)**: at `|x| = 2` the unit ball acts as the point charge `4π/3`:
   potential `2π/3`.
4. **Consistency at the surface**: the inside formula tends to `4πR²/3` at `|x| = R`, the value of
   the outside formula there.
5. **Known answer (energy)**: for `R = 1` the self-energy is `16π²/15`, i.e. `(3/5) Q²` with
   `Q = 4π/3`.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics.BohrWheelerCoulombEnergyTest

open MeasureTheory Set Real

/-- Tests 1–2: the centre of the ball. -/
example (R : ℝ) (hR : 0 < R) :
    ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R, 1 / ‖(0 : EuclideanSpace ℝ (Fin 3)) - y‖ =
      2 * π * R ^ 2 := by
  rw [uniformBall_potential_inside R hR 0 (by simpa using hR)]
  simp

/-- Tests 1 and 3: the far field of the unit ball at distance 2. -/
example :
    ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      1 / ‖EuclideanSpace.single (0 : Fin 3) (2 : ℝ) - y‖ = 2 * π / 3 := by
  have hn : ‖EuclideanSpace.single (0 : Fin 3) (2 : ℝ)‖ = 2 := by
    rw [EuclideanSpace.norm_eq]; simp
  rw [uniformBall_potential_outside 1 one_pos _ (by rw [hn]; norm_num), hn]
  ring

/-- Test 4: inside and outside formulas agree on the surface `|x| = R`. -/
example (R : ℝ) (hR : 0 < R) :
    2 * π * (R ^ 2 - R ^ 2 / 3) = 4 * π * R ^ 3 / 3 / R := by
  field_simp
  ring

/-- Test 5: the unit sphere. -/
example : coulombSelfEnergy (Metric.ball 0 1) = 16 * π ^ 2 / 15 := by
  rw [coulombSelfEnergy_ball 1 one_pos]
  ring

/-- Test 5, charge form. -/
example : coulombSelfEnergy (Metric.ball 0 1) = 3 / 5 * (4 * π / 3) ^ 2 := by
  rw [coulombSelfEnergy_ball_charge 1 one_pos]
  ring

end Coelestis.NuclearPhysics.BohrWheelerCoulombEnergyTest
