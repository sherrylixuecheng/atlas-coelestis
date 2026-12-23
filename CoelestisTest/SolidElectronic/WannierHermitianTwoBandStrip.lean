import Coelestis.SolidElectronic.WannierHermitianTwoBandStrip

/-!
# BS-10 · Tests for the Hermitian two-band strip

Non-vacuity: the constant entire periodic model `a = 1`, `b = 0` is real on the real axis
and gapped, so `wannier_hermitian_two_band_strip` applies; the purely imaginary coupling
`a = 0`, `b = i` has real `a`, so `wannier_hermitian_discriminant_re` evaluates its
discriminant as `0² + |i|² = 1`. Known answer: the Schwarz reflection of the constant `i`
is `-i`, and the discriminant computed directly is `1`.
-/

set_option autoImplicit false

open Complex

namespace Coelestis.SolidElectronic

/-- Known answer: the reflection of the constant coupling `i` is `-i`. -/
example : wannierHermitianReflection (fun _ => I) 0 = -I := by
  simp [wannierHermitianReflection]

/-- Known answer: a purely imaginary off-diagonal coupling opens a unit gap. -/
example : (((fun _ : ℂ => 0) (0 : ℝ)) ^ 2 + I *
    wannierHermitianReflection (fun _ => I) (0 : ℝ)).re = 1 := by
  norm_num [wannierHermitianReflection, Complex.mul_re]

/-- Through `wannier_hermitian_discriminant_re`: the discriminant is `0² + ‖i‖² = 1`. -/
example : ((0 : ℂ) ^ 2 + I * wannierHermitianReflection (fun _ => I) ((0 : ℝ) : ℂ)).re = 1 :=
  (wannier_hermitian_discriminant_re (fun _ => 0) (fun _ => I) 0 (by simp)).trans
    (by simp)

/-- Non-vacuity: the constant gapped model satisfies all hypotheses of the strip theorem. -/
example := wannier_hermitian_two_band_strip (fun _ => 1) (fun _ => 0)
  (differentiable_const _) (differentiable_const _) (fun _ => rfl) (fun _ => rfl)
  (fun _ => by simp) (fun _ => Or.inl one_ne_zero)

private theorem expNegI_periodic :
    Function.Periodic (fun z : ℂ => Complex.exp (-Complex.I * z)) (2 * Real.pi : ℂ) := by
  intro z
  simp only
  rw [mul_add, Complex.exp_add]
  have h : -Complex.I * (2 * (Real.pi : ℂ)) = -(2 * Real.pi * Complex.I) := by ring
  rw [h, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]

/-- A dispersing Hermitian model (Rice–Mele type with unit staggering): `a ≡ 1`, `b(z) = e^{−iz}`,
entire and `2π`-periodic, gapped because `a ≠ 0`. The strip theorem applies. -/
example := wannier_hermitian_two_band_strip (fun _ => 1) (fun z => Complex.exp (-Complex.I * z))
  (differentiable_const _) (Complex.differentiable_exp.comp (differentiable_id.const_mul _))
  (fun _ => rfl) expNegI_periodic (fun _ => by simp) (fun _ => Or.inl one_ne_zero)

end Coelestis.SolidElectronic
