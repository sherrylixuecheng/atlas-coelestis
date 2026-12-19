import Mathlib

/-!
# NE-19 · Radial collision invariants characterize Maxwell weights

A radial logarithm of a positive distribution depends only on kinetic
energy in the drift frame. The collision from ((√a, √b), 0) to
((√a, 0), (0, √b)) conserves momentum and energy. It forces additivity
of the radial logarithm after subtracting its value at zero.
Differentiability then makes the logarithm affine on nonnegative
energies. Integrable Maxwell distributions need a negative slope.
The unrestricted nonradial classification requires another argument.
-/

set_option autoImplicit false
open Set intervalIntegral

namespace Coelestis.Nonequilibrium

def radialCollisionEnergy (x : ℝ × ℝ) : ℝ := x.1 ^ 2 + x.2 ^ 2

theorem radial_collision_invariant_affine (F F' : ℝ → ℝ)
    (hd : ∀ e, HasDerivAt F (F' e) e)
    (hcoll : ∀ u v a b : ℝ × ℝ, u + v = a + b →
      radialCollisionEnergy u + radialCollisionEnergy v =
        radialCollisionEnergy a + radialCollisionEnergy b →
      F (radialCollisionEnergy u) + F (radialCollisionEnergy v) =
        F (radialCollisionEnergy a) + F (radialCollisionEnergy b))
    (x : ℝ) (hx : 0 ≤ x) :
    F x = F 0 + F' 0 * x := by
  sorry
end Coelestis.Nonequilibrium
