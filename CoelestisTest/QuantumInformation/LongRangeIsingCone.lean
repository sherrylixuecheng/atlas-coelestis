import Coelestis.QuantumInformation.LongRangeIsingCone

/-!
Known answers: no commutator at zero angle, the maximal value two at `θ = π/4`.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation.Test

open Coelestis.QuantumInformation

/-- At zero coupling the commutator entry vanishes. -/
example : ‖isingCommutator 0 (0, 0) (1, 1)‖ = 0 := by
  rw [norm_isingCommutator_corner]
  simp

/-- The entry reaches its maximal size two. -/
example : ‖isingCommutator (Real.pi / 4) (0, 0) (1, 1)‖ = 2 := by
  rw [norm_isingCommutator_corner, show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
    Real.sin_pi_div_two, abs_one, mul_one]

/-- The inverse-square law is covered. -/
example : ¬ ∃ C v μ : ℝ, 0 < μ ∧ ∀ r : ℕ, 1 ≤ r → ∀ t : ℝ, 0 ≤ t →
    ‖isingCommutator (powerCoupling (2 : ℕ) r * t) (0, 0) (1, 1)‖ ≤
      C * Real.exp (v * t - μ * r) :=
  no_uniform_exponential_tail 2 one_le_two

end Coelestis.QuantumInformation.Test
