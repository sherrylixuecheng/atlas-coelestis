import Mathlib
set_option autoImplicit false
namespace Coelestis.SoftMatter
/-- PS-14 statement mirror with the angular partition function expanded. -/
theorem maierSaupe_continuum_jump_exists :
    ∃ (b y : ℝ), 1 / 10 < b ∧ 0 < y ∧
      b * (0 : ℝ) ^ 2 - Real.log
          (∫ u in (-1 : ℝ)..1, Real.exp (0 * ((3 * u ^ 2 - 1) / 2)) / 2) = 0 ∧
      b * y ^ 2 - Real.log
          (∫ u in (-1 : ℝ)..1, Real.exp (y * ((3 * u ^ 2 - 1) / 2)) / 2) = 0 ∧
      (∀ x, 0 ≤ x →
        0 ≤ b * x ^ 2 - Real.log
          (∫ u in (-1 : ℝ)..1, Real.exp (x * ((3 * u ^ 2 - 1) / 2)) / 2)) := by sorry
end Coelestis.SoftMatter
