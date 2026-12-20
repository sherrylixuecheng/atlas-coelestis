import Coelestis.QuantumDynamics.StrangSplittingError
set_option autoImplicit false
namespace Coelestis.QuantumDynamics
open NormedSpace Finset
variable {R : Type*} [NormedRing R] [NormOneClass R] [NormedAlgebra ℝ R] [CompleteSpace R]
/-- Human reference: Strang's symmetric splitting, SIAM J. Numer. Anal. 5
(1968), 506, https://doi.org/10.1137/0705041. -/
theorem strang_parent_global_error (A B : R) {n : ℕ} (hn : 0 < n) :
    ‖(exp ((2 * n : ℝ)⁻¹ • A) * exp ((n : ℝ)⁻¹ • B) * exp ((2 * n : ℝ)⁻¹ • A)) ^ n -
        exp (A + B)‖ ≤ (‖A‖ + ‖B‖) ^ 3 * Real.exp (‖A‖ + ‖B‖) / (3 * n ^ 2) :=
  strang_global_error A B hn
end Coelestis.QuantumDynamics
