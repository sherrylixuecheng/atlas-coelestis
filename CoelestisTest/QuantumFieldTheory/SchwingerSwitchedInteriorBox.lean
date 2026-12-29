import Coelestis.QuantumFieldTheory.SchwingerSwitchedInteriorBox

/-! A trimmed pulse with unit crossing-time spacing retains exactly
the crossings at times 2 and 3; a crossing exactly at the lower
margin is excluded. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

example : schwingerInteriorBins 1 (2 * Real.pi) 4 1 = {2, 3} := by
  have hπ : 2 * Real.pi ≠ 0 := by positivity
  have h : (1 : ℝ) * (2 * Real.pi) / (2 * Real.pi) = 1 := by simp [hπ]
  simp only [schwingerInteriorBins, h, one_mul]
  norm_num <;> decide

example : schwingerCrossingTime 1 (2 * Real.pi) 2 = 2 := by
  have hπ : 2 * Real.pi ≠ 0 := by positivity
  simp [schwingerCrossingTime, hπ]

/-- The endpoint assumptions can hold for a positive transverse mass
at both ends of a crossing. -/
example : IsSchwingerInteriorEndpoints 7 24 1 2 (4 / 5, -3 / 5) (-3 / 5, 4 / 5) := by
  have h₀ : Real.sqrt ((-(7 : ℝ)) ^ 2 + 24 ^ 2) = 25 := by
    rw [show (-(7 : ℝ)) ^ 2 + 24 ^ 2 = 25 ^ 2 by norm_num, Real.sqrt_sq_eq_abs]
    norm_num
  have h₁ : Real.sqrt ((7 : ℝ) ^ 2 + 24 ^ 2) = 25 := by simpa only [even_two.neg_pow] using h₀
  norm_num [IsSchwingerInteriorEndpoints, Complex.normSq_apply, h₀, h₁]

end Coelestis.QuantumFieldTheory
