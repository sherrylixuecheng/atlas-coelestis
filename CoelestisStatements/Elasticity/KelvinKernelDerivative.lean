import Mathlib

/-!
# EA-21 · Derivative of the Kelvin point-force kernel off its pole

Write x = r n and differentiate the i-th displacement along x + t v.
The scalar inputs d, q, nf, vf stand for n·v, |v|², n·F, v·F.
A is the positive prefactor denominator 16πμ(1−ν). This calculates
the gradient used for traction, leaving the distributional source open.
-/

set_option autoImplicit false
namespace Coelestis.Elasticity

noncomputable def kelvinRay (A ν r d q Fi ni vi nf vf t : ℝ) : ℝ :=
  let R := Real.sqrt (r ^ 2 + 2 * r * d * t + q * t ^ 2)
  ((3 - 4 * ν) * Fi / R + ((r * nf + t * vf) * (r * ni + t * vi)) / R ^ 3) / A

theorem kelvinRay_derivative (A ν r d q Fi ni vi nf vf : ℝ) (hA : 0 < A) (hr : 0 < r) :
    HasDerivAt (kelvinRay A ν r d q Fi ni vi nf vf)
      ((-(3 - 4 * ν) * Fi * d + vf * ni + nf * vi - 3 * d * nf * ni) / (A * r ^ 2)) 0 := by
  sorry

theorem kelvinRay_normal (A ν r Fi ni nf : ℝ) (hA : 0 < A) (hr : 0 < r) :
    deriv (kelvinRay A ν r 1 1 Fi ni ni nf nf) 0 =
      (-((3 - 4 * ν) * Fi) - nf * ni) / (A * r ^ 2) := by
  sorry

end Coelestis.Elasticity
