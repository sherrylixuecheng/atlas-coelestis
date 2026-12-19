import Mathlib

/-!
# Stark phase certificate

Multiplication by a ladder phase preserves each coefficient's magnitude.
The statement and proof modules share this certificate when defining phase
multiplication on square-summable ladder coefficients.
-/

set_option autoImplicit false

namespace CoelestisShared.StarkPhase

/-- The phase at any real ladder energy has unit modulus. -/
theorem normEnergyPhase (E hbar τ : ℝ) :
    ‖Complex.exp (-Complex.I * (E : ℂ) / (hbar : ℂ) * (τ : ℂ))‖ = 1 := by
  have h : -Complex.I * (E : ℂ) / (hbar : ℂ) * (τ : ℂ) =
      ((-(E / hbar * τ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

end CoelestisShared.StarkPhase
