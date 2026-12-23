import Coelestis.Nonequilibrium.RadialMaxwellCollisionInvariant

/-!
# Tests for NE-50 · Radial collision invariants are affine in the energy

1. **The hypotheses hold together**: `F e = 3 − 2 e` is differentiable with `F' = −2` and is
   additive over every elastic two-body collision; the theorem then gives
   `F 5 = F 0 + F' 0 · 5`.
2. **Known answer**: the energy of the velocity `(3, 4)` is `25`.
-/

set_option autoImplicit false

namespace Coelestis.Nonequilibrium

example : radialCollisionEnergy (3, 4) = 25 := by norm_num [radialCollisionEnergy]

-- Test 1: an affine invariant with nonzero intercept and slope, evaluated at `x = 5`.
example : (3 : ℝ) - 2 * 5 = (3 - 2 * 0) + (-2) * 5 :=
  radial_collision_invariant_affine (fun e => 3 - 2 * e) (fun _ => -2)
    (fun e => by simpa using ((hasDerivAt_id e).const_mul (2 : ℝ)).const_sub (3 : ℝ))
    (fun u v a b _ h => by linarith) 5 (by norm_num)

end Coelestis.Nonequilibrium
