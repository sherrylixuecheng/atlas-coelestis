import Coelestis.MaterialsResponse.WiedemannFranzQuadraticTransport

/-!
# Tests for MR-08 · Quadratic transport distribution

1. Nonvacuity: `k_B T = 1` satisfies the hypothesis and gives a strict excess.
2. Known answer: `K₀ = (k_B T)² π²/3`.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse.Test

/-- Test 1: the Lorenz ratio exceeds `π²/3` at `k_B T = 1`. -/
example : Real.pi ^ 2 / 3 * 1 ^ 2 <
    (quadraticKineticIntegral 1 2 -
      quadraticKineticIntegral 1 1 ^ 2 / quadraticKineticIntegral 1 0) /
        quadraticKineticIntegral 1 0 :=
  (quadraticTransport_lorenz_gt one_pos).2.2

/-- Test 2: the zeroth kinetic integral at `k_B T = 2`. -/
example : quadraticKineticIntegral 2 0 = 2 ^ 2 * (Real.pi ^ 2 / 3) := by
  rw [quadraticKineticIntegral_eq two_pos 0]
  change (2 : ℝ) ^ 2 * (∫ x : ℝ, x ^ 2 * OMAI.PhyslibBridge.Sommerfeld.fermiWindow x) = _
  rw [OMAI.PhyslibBridge.Sommerfeld.integral_sq_mul_fermiWindow]

end Coelestis.MaterialsResponse.Test
