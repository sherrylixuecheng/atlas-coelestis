import Coelestis.QuantumFoundations.ParticleInBox

/-!
# Tests for the particle in a box

* Known answer: `ħ = 1`, `m = 1/2`, `L = π` give `E_1 = 1` and `E_2 = 4`.
* Known answer: `ψ_1(1) = √(2/2) sin(π/2) = 1` in a box of length `2`.
* Non-vacuity: the orthonormality theorem in a box of length `1` gives norm `1` for `n = 1` and
  overlap `0` between `n = 1` and `n = 2`.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFoundations

open Real

example : boxEnergy 1 (1 / 2) π 1 = 1 := by
  have := pi_pos.ne'
  unfold boxEnergy; push_cast; field_simp

example : boxEnergy 1 (1 / 2) π 2 = 4 := by
  have := pi_pos.ne'
  unfold boxEnergy; push_cast; field_simp; ring

example : boxState 2 1 1 = 1 := by
  unfold boxState
  rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.sqrt_one,
    show ((1 : ℕ) : ℝ) * π * 1 / 2 = π / 2 by push_cast; ring, sin_pi_div_two, one_mul]

example : ∫ x in (0 : ℝ)..1, boxState 1 1 x * boxState 1 1 x = 1 := by
  simpa using boxState_orthonormal one_pos (le_refl 1) (le_refl 1)

example : ∫ x in (0 : ℝ)..1, boxState 1 1 x * boxState 1 2 x = 0 := by
  simpa using boxState_orthonormal one_pos (le_refl 1) (by norm_num : 1 ≤ 2)

example (x : ℝ) : -((1 : ℝ) ^ 2 / (2 * (1 / 2))) * deriv (deriv (boxState π 1)) x =
    boxEnergy 1 (1 / 2) π 1 * boxState π 1 x :=
  (boxState_eigen pi_pos (by norm_num) 1).1 x

end Coelestis.QuantumFoundations
