import CoelestisStatements.QuantumDynamics.StrangSplittingError
import Mathlib
set_option autoImplicit false
namespace Coelestis.QuantumDynamics
open NormedSpace Finset
variable {R : Type*} [NormedRing R] [NormOneClass R] [NormedAlgebra ℝ R] [CompleteSpace R]
theorem strang_parent_global_error (A B : R) {n : ℕ} (hn : 0 < n) :
    ‖(exp ((2 * n : ℝ)⁻¹ • A) * exp ((n : ℝ)⁻¹ • B) * exp ((2 * n : ℝ)⁻¹ • A)) ^ n -
        exp (A + B)‖ ≤ (‖A‖ + ‖B‖) ^ 3 * Real.exp (‖A‖ + ‖B‖) / (3 * n ^ 2) := by
  exact strang_global_error A B hn
end Coelestis.QuantumDynamics
