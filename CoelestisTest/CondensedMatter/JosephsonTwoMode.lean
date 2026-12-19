import Coelestis.CondensedMatter.JosephsonTwoMode

set_option autoImplicit false

namespace Coelestis.CondensedMatter

-- A phase difference π/2 gives maximal positive current with a nonzero voltage.
example : (2 : ℝ) * (2 * 1 * 1) = 4 * Real.sin (Real.pi / 2) ∧
    (0 : ℝ) - (-2) = 2 := by
  have h₁ : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp
  have h₂ : Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp
  have h := josephson_twoMode_balanced 1 1 1 1 2 0 1 1 (-1) (-2) 0 (Real.pi / 2)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [h₁]; push_cast; ring) (by rw [h₂]; push_cast; ring)
  convert h using 1 <;> norm_num

end Coelestis.CondensedMatter
