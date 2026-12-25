import CoelestisStatements.RateTheory.InstantonRingPolymer
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Convex

/-!
# The rotated-contour prescription as an analytic continuation (RT-13)

Theory. At a barrier saddle the Gaussian integral in the negative-curvature direction diverges.
The Im F prescription (`rotatedSaddleIntegral`) rotates that coordinate, `y ↦ −i y`, and keeps
one half of the result. This module justifies the prescription in one dimension: the half-line
Gaussian `G(b) = ∫_0^∞ e^{−b x²} dx = ½ (π/b)^{1/2}` (`Re b > 0`) has a unique analytic
continuation to `U = {Re b > 0} ∪ {Im b > 0}`, and its boundary value at a negative curvature
`b = κ < 0`, approached from `Im b > 0` (the `+i0` prescription), is exactly the rotated
half-line integral `−i ∫_0^∞ e^{−κ (−i y)²} dy = −(i/2) √(π/|κ|)`. Approached from `Im b < 0`
it is the complex conjugate `+(i/2) √(π/|κ|)`; the choice of side fixes the sign of `Im Z`.
The factor `½` of the prescription is the half line: `½ ∫_ℝ = ∫_0^∞` for the even integrand.

Setting: `κ < 0` real; principal branch of `z^{1/2}` (Mathlib's `cpow`).

Contents.
* `cpow_half_of_im_neg`, `cpow_half_of_im_pos`: `z^{1/2} = ∓ i (−z)^{1/2}` for `Im z ≶ 0`.
* `halfGaussian`: `b ↦ ½ (π/b)^{1/2}`; `halfGaussian_eq_integral` (`Re b > 0`);
  `halfGaussian_differentiableOn` on `U`; `halfGaussian_unique_continuation` (identity theorem).
* `halfGaussian_tendsto_upper`, `halfGaussian_tendsto_lower`: the boundary values at `κ < 0`.
* `rotated_half_line_eq`, `rotated_full_line_half_eq`: the rotated integrals of the
  prescription.
* `rotated_contour_justified`: every analytic continuation of the half-line Gaussian to `U`
  has boundary value at `κ` (from `Im b > 0`) equal to the rotated half-line integral.

Not covered: the multidimensional product over eigen-directions (the positive directions are
ordinary Gaussians, `integral_gaussian_complex`); the cubic or quartic corrections that make
the barrier integral itself, not only its Gaussian approximation, analytic in the deformation.

Catalogue id: RT-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Set Complex
open scoped Real

namespace Coelestis.RateTheory

/-- Branch identity: `z^{1/2} = −i (−z)^{1/2}` when `Im z < 0`. -/
theorem cpow_half_of_im_neg (z : ℂ) (hz : z.im < 0) :
    z ^ (1 / 2 : ℂ) = -I * (-z) ^ (1 / 2 : ℂ) := by
  sorry

/-- Branch identity: `z^{1/2} = i (−z)^{1/2}` when `Im z > 0`. -/
theorem cpow_half_of_im_pos (z : ℂ) (hz : 0 < z.im) :
    z ^ (1 / 2 : ℂ) = I * (-z) ^ (1 / 2 : ℂ) := by
  sorry

/-- The half-line Gaussian as a function of the curvature: `½ (π/b)^{1/2}`. -/
noncomputable def halfGaussian (b : ℂ) : ℂ := (π / b) ^ (1 / 2 : ℂ) / 2

/-- For `Re b > 0` it is the half-line Gaussian integral. -/
theorem halfGaussian_eq_integral (b : ℂ) (hb : 0 < b.re) :
    ∫ x : ℝ in Ioi 0, cexp (-b * (x : ℂ) ^ 2) = halfGaussian b := by
  sorry

/-- The continuation domain `{Re b > 0} ∪ {Im b > 0}`. -/
def continuationDomain : Set ℂ := {b | 0 < b.re} ∪ {b | 0 < b.im}

theorem div_mem_slitPlane (b : ℂ) (hb : b ∈ continuationDomain) : (π : ℂ) / b ∈ slitPlane := by
  sorry

theorem continuationDomain_ne_zero (b : ℂ) (hb : b ∈ continuationDomain) : b ≠ 0 := by
  sorry

/-- The continuation is holomorphic on `U`. -/
theorem halfGaussian_differentiableOn : DifferentiableOn ℂ halfGaussian continuationDomain := by
  sorry

theorem continuationDomain_isOpen : IsOpen continuationDomain := by
  sorry

theorem continuationDomain_isPreconnected : IsPreconnected continuationDomain := by
  sorry

/-- **Uniqueness of the continuation.** A function holomorphic on `U` that equals the half-line
Gaussian integral for `Re b > 0` is `halfGaussian` on all of `U`. -/
theorem halfGaussian_unique_continuation (G : ℂ → ℂ)
    (hG : DifferentiableOn ℂ G continuationDomain)
    (hEq : ∀ b : ℂ, 0 < b.re → G b = ∫ x : ℝ in Ioi 0, cexp (-b * (x : ℂ) ^ 2)) :
    EqOn G halfGaussian continuationDomain := by
  sorry

/-- The boundary value at `κ < 0` from the upper half-plane: `−(i/2) √(π/|κ|)`. -/
theorem halfGaussian_tendsto_upper (κ : ℝ) (hκ : κ < 0) :
    Tendsto halfGaussian (𝓝[{b : ℂ | 0 < b.im}] (κ : ℂ))
      (𝓝 (-I * (Real.sqrt (π / -κ) : ℂ) / 2)) := by
  sorry

/-- The boundary value at `κ < 0` from the lower half-plane: `+(i/2) √(π/|κ|)`. -/
theorem halfGaussian_tendsto_lower (κ : ℝ) (hκ : κ < 0) :
    Tendsto halfGaussian (𝓝[{b : ℂ | b.im < 0}] (κ : ℂ))
      (𝓝 (I * (Real.sqrt (π / -κ) : ℂ) / 2)) := by
  sorry

/-- The rotated half-line integral of the prescription at `κ < 0`:
`r ∫_0^∞ e^{−κ (r y)²} dy = −(i/2) √(π/|κ|)` with `r = rotationFactor κ = −i`. -/
theorem rotated_half_line_eq (κ : ℝ) (hκ : κ < 0) :
    rotationFactor κ * ∫ y : ℝ in Ioi 0, cexp (-(κ : ℂ) * (rotationFactor κ * y) ^ 2) =
      -I * (Real.sqrt (π / -κ) : ℂ) / 2 := by
  sorry

/-- The prescription's form: one half of the rotated full-line integral equals the rotated
half-line integral. -/
theorem rotated_full_line_half_eq (κ : ℝ) (hκ : κ < 0) :
    (1 / 2 : ℂ) * (rotationFactor κ * ∫ y : ℝ, cexp (-(κ : ℂ) * (rotationFactor κ * y) ^ 2)) =
      -I * (Real.sqrt (π / -κ) : ℂ) / 2 := by
  sorry

/-- **Justification of the rotated-contour prescription (one direction).** Let `G` be any
holomorphic function on `U = {Re b > 0} ∪ {Im b > 0}` that equals the half-line Gaussian
`∫_0^∞ e^{−b x²} dx` for `Re b > 0`. At a negative curvature `κ < 0` its boundary value from
`Im b > 0` exists and equals the prescription's rotated integral
`½ r ∫_ℝ e^{−κ (r y)²} dy`, `r = −i`. -/
theorem rotated_contour_justified (κ : ℝ) (hκ : κ < 0) (G : ℂ → ℂ)
    (hG : DifferentiableOn ℂ G continuationDomain)
    (hEq : ∀ b : ℂ, 0 < b.re → G b = ∫ x : ℝ in Ioi 0, cexp (-b * (x : ℂ) ^ 2)) :
    Tendsto G (𝓝[{b : ℂ | 0 < b.im}] (κ : ℂ))
      (𝓝 ((1 / 2 : ℂ) *
        (rotationFactor κ * ∫ y : ℝ, cexp (-(κ : ℂ) * (rotationFactor κ * y) ^ 2)))) := by
  sorry

end Coelestis.RateTheory
