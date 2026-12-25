import Coelestis.RateTheory.InstantonContourContinuation

/-!
# Tests for the analytic continuation behind the rotated contour (RT-13)

* Known answer: `halfGaussian 1 = √π / 2`.
* Known answer: at `κ = −1` the rotated half-line integral is `−i √π / 2`.
* Non-vacuity: the hypotheses of `rotated_contour_justified` hold for `G = halfGaussian`.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Set Complex
open scoped Real

namespace CoelestisTest.RateTheory

open Coelestis.RateTheory

theorem halfGaussian_one : halfGaussian 1 = (Real.sqrt π : ℂ) / 2 := by
  rw [halfGaussian, div_one, Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]
  push_cast
  ring_nf

theorem rotated_half_line_minus_one :
    rotationFactor (-1) * ∫ y : ℝ in Ioi 0, cexp (-((-1 : ℝ) : ℂ) * (rotationFactor (-1) * y) ^ 2) =
      -I * (Real.sqrt π : ℂ) / 2 := by
  rw [rotated_half_line_eq (-1) (by norm_num)]
  norm_num

/-- Non-vacuity: the half-line Gaussian itself satisfies the hypotheses. -/
theorem rotated_contour_witness :
    Tendsto halfGaussian (𝓝[{b : ℂ | 0 < b.im}] ((-1 : ℝ) : ℂ))
      (𝓝 ((1 / 2 : ℂ) * (rotationFactor (-1) *
        ∫ y : ℝ, cexp (-((-1 : ℝ) : ℂ) * (rotationFactor (-1) * y) ^ 2)))) :=
  rotated_contour_justified (-1) (by norm_num) halfGaussian halfGaussian_differentiableOn
    fun b hb => (halfGaussian_eq_integral b hb).symm

end CoelestisTest.RateTheory
