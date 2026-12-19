import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Quadrupolar moment of the Onsager rod kernel (PS-13)

Project the leading slender-rod excluded volume onto P₂ with the uniform
polar-angle density. The resulting negative coefficient gives the sign of
the quadrupolar contribution from excluded volume. Entropic competition,
ordered minimizers and coexistence are outside this calculation.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

/-- The signed second-Legendre moment of the slender-rod excluded-volume kernel. -/
theorem onsager_quadrupole_excluded_volume (L D : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi,
      (2 * L ^ 2 * D * |Real.sin θ|) * (Real.sin θ / 2) *
        ((3 * Real.cos θ ^ 2 - 1) / 2)) = -(Real.pi * L ^ 2 * D) / 16 := by
  have hMixed : IntervalIntegrable (fun θ => 3 * (Real.sin θ ^ 2 * Real.cos θ ^ 2))
      MeasureTheory.volume 0 Real.pi := by
    exact (show Continuous (fun θ => 3 * (Real.sin θ ^ 2 * Real.cos θ ^ 2)) by
      fun_prop).intervalIntegrable _ _
  have hSin : IntervalIntegrable (fun θ => Real.sin θ ^ 2) MeasureTheory.volume 0 Real.pi :=
    (Real.continuous_sin.pow 2).intervalIntegrable _ _
  calc
    _ = ∫ θ in (0 : ℝ)..Real.pi,
        (L ^ 2 * D / 2) * (3 * (Real.sin θ ^ 2 * Real.cos θ ^ 2) - Real.sin θ ^ 2) := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      dsimp
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hMixed hSin,
        intervalIntegral.integral_const_mul, integral_sin_sq_mul_cos_sq, integral_sin_sq]
      have hFour : Real.sin (4 * Real.pi) = 0 := by
        rw [show 4 * Real.pi = (4 : ℤ) * Real.pi by norm_num]
        exact Real.sin_int_mul_pi 4
      rw [hFour]
      simp only [mul_zero, Real.sin_zero, Real.sin_pi, zero_mul, sub_zero]
      ring

end Coelestis.SoftMatter
