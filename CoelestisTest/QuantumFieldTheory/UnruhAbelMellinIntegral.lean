import Coelestis.QuantumFieldTheory.UnruhAbelMellinIntegral

/-! QF-24 · A genuine nonreal damping reproduces the elementary Laplace integral. -/
set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory

example : unruhDampedMellin 1 0 (1 + Complex.I) = (1 + Complex.I)⁻¹ := by
  rw [unruh_mellin_complex_damping 1 0 zero_lt_one _ (by simp)]
  simp [unruhMellinCoefficient, Complex.cpow_neg_one, Complex.Gamma_one]

end Coelestis.QuantumFieldTheory
