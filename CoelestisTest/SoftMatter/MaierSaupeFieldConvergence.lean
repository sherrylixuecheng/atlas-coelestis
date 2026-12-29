import Coelestis.SoftMatter.MaierSaupeFieldConvergence

/-! PS-90 · The isotropic fixed point and convergence of a strictly negative starting field. -/

set_option autoImplicit false

namespace CoelestisTest.SoftMatter

open Coelestis.SoftMatter MeasureTheory Filter
open scoped Topology ENNReal

/-- The actual angular update fixes the isotropic field. -/
example (b : ℝ) : maierSaupeFieldUpdate b 0 = 0 := by
  have hUniform : maierSaupeGibbsDensity 0 = fun _ => 1 := by
    funext u
    norm_num [maierSaupeGibbsDensity, maierSaupeAngularZ, intervalIntegral.integral_const, smul_eq_mul]
  have hMoment : (∫ u, maierSaupePolarOrder u ∂maierSaupeAngularMeasure) = 0 := by
    calc
      _ = ∫ u in (-1 : ℝ)..1, maierSaupePolarOrder u / 2 := by
        rw [maierSaupeAngularMeasure, integral_smul_measure, ENNReal.toReal_inv,
          intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        norm_num [smul_eq_mul, div_eq_mul_inv, integral_mul_const]
        ring
      _ = 0 := maierSaupe_isotropic_moments.1
  rw [maierSaupeFieldUpdate, hUniform, maierSaupeDensityMoment]
  simp only [one_mul, hMoment, zero_div]

/-- At unit inverse coupling the initially negative field minus two has an increasing orbit
and tends to a fixed point inside the bound one half. -/
example :
    let orbit (n : ℕ) := (maierSaupeFieldUpdate 1)^[n] (-2)
    Monotone orbit ∧ ∃ y : ℝ, Tendsto orbit atTop (𝓝 y) ∧
      maierSaupeFieldUpdate 1 y = y ∧ |y| ≤ 1 / 2 := by
  obtain ⟨hDirection, y, hLimit, hFixed, hBound⟩ :=
    maierSaupe_field_iteration_converges 1 (-2) (by norm_num)
  refine ⟨?_, y, hLimit, hFixed, by simpa only [mul_one] using hBound⟩
  rcases hDirection with hUp | hDown
  · exact hUp
  · have hFirst := maierSaupe_field_update_bound 1 (-2) (by norm_num)
    have hLater : maierSaupeFieldUpdate 1 (-2) ≤ -2 := by
      simpa only [Function.iterate_zero_apply, Function.iterate_one] using
        hDown (by decide : (0 : ℕ) ≤ 1)
    have hLower := (abs_le.mp hFirst).1
    linarith

end CoelestisTest.SoftMatter
