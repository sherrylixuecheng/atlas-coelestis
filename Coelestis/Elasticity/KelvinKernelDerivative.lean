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
  let R := fun t : ℝ => Real.sqrt (r ^ 2 + 2 * r * d * t + q * t ^ 2)
  have hzero : R 0 = r := by simp [R, Real.sqrt_sq hr.le]
  have hne : R 0 ≠ 0 := by rw [hzero]; exact hr.ne'
  have ht := hasDerivAt_id' (0 : ℝ)
  have hs : HasDerivAt (fun t : ℝ => r ^ 2 + 2 * r * d * t + q * t ^ 2) (2 * r * d) 0 := by
    have h := ((ht.const_mul (2 * r * d)).const_add (r ^ 2)).add ((ht.pow 2).const_mul q)
    change HasDerivAt (fun t : ℝ => r ^ 2 + 2 * r * d * t + q * t ^ 2) _ 0 at h
    simpa [show (2 : ℕ) - 1 = 1 from rfl] using h
  have hR : HasDerivAt R d 0 := by
    apply (hs.sqrt (by simp [hr.ne'])).congr_deriv
    change (2 * r * d) / (2 * R 0) = d
    rw [hzero]
    field_simp [hr.ne'] <;> ring
  have hf := (ht.mul_const vf).const_add (r * nf)
  have hi := (ht.mul_const vi).const_add (r * ni)
  have h := (((hasDerivAt_const (0 : ℝ) ((3 - 4 * ν) * Fi)).div hR hne).add
    ((hf.mul hi).div (hR.pow 3) (pow_ne_zero 3 hne))).div_const A
  apply h.congr_deriv
  simp [hzero]
  field_simp [hA.ne', hr.ne'] <;> ring

theorem kelvinRay_normal (A ν r Fi ni nf : ℝ) (hA : 0 < A) (hr : 0 < r) :
    deriv (kelvinRay A ν r 1 1 Fi ni ni nf nf) 0 =
      (-((3 - 4 * ν) * Fi) - nf * ni) / (A * r ^ 2) := by
  rw [(kelvinRay_derivative A ν r 1 1 Fi ni ni nf nf hA hr).deriv]
  ring

end Coelestis.Elasticity
