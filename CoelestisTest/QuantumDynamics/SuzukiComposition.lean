import Coelestis.QuantumDynamics.SuzukiComposition

/-!
# Tests for QD-08 · the cubic case

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace CoelestisTest.QuantumDynamics

open Coelestis.QuantumDynamics

/-- Coefficients for a second-order product formula exist. -/
example : ∃ p q : ℝ, 0 < p ∧ q < 0 ∧ 4 * p + q = 1 ∧ 4 * p ^ 3 + q ^ 3 = 0 :=
  suzuki_coefficients 3 (by decide) le_rfl

end CoelestisTest.QuantumDynamics
