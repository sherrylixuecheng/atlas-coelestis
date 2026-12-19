import Coelestis.Plasma.LorentzianForcedResponse

/-!
# PL-08 · Dispersion poles of the causal density resolvent

Compute the Laplace transform of the actual sine memory in the forced
density formula. For nonzero plasma frequency its continued rational
kernel has denominator (z+a)² + ω². Both roots are strictly in the
left half-plane when a = w |k| > 0. The transform integral is evaluated
only for Re z > −a. The roots are continuation poles, not unstable
ordinary real-axis velocity eigenmodes.
-/

set_option autoImplicit false
open Complex MeasureTheory Set
namespace Coelestis.Plasma

theorem lorentzian_resolvent_laplace (a ω : ℝ) (z : ℂ) (hz : -a < z.re) :
    (∫ t : ℝ in Ioi 0, Complex.exp (-z * t) * lorentzianSineKernel a ω t) =
      (ω : ℂ) / ((z + a)^2 + (ω : ℂ)^2) := by
  let p := -(z + a) + (ω : ℂ) * I
  let m := -(z + a) - (ω : ℂ) * I
  have pNeg : p.re < 0 := by simp [p]; linarith
  have mNeg : m.re < 0 := by simp [m]; linarith
  have pNonzero : p ≠ 0 := by
    intro hz'
    simp [hz'] at pNeg
  have mNonzero : m ≠ 0 := by
    intro hz'
    simp [hz'] at mNeg
  have pointwise (t : ℝ) :
      Complex.exp (-z * t) * lorentzianSineKernel a ω t =
        (Complex.exp (m * t) - Complex.exp (p * t)) * (I / 2) := by
    unfold lorentzianSineKernel
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_sin, Complex.sin,
      show m * t = (-z * t + ((-a*t : ℝ) : ℂ)) + (-((ω*t : ℝ) : ℂ)) * I by
        dsimp only [m]; push_cast; ring,
      show p * t = (-z * t + ((-a*t : ℝ) : ℂ)) + ((ω*t : ℝ) : ℂ) * I by
        dsimp only [p]; push_cast; ring]
    simp only [Complex.exp_add]
    ring
  have factored : (z + a)^2 + (ω : ℂ)^2 = m * p := by
    calc
      _ = (-(z + a))^2 - ((ω : ℂ) * I)^2 := by rw [neg_sq, mul_pow, I_sq]; ring
      _ = p * m := sq_sub_sq _ _
      _ = _ := mul_comm p m
  simp_rw [pointwise]
  rw [integral_mul_const, integral_sub (integrableOn_exp_mul_complex_Ioi mNeg 0)
    (integrableOn_exp_mul_complex_Ioi pNeg 0), integral_exp_mul_complex_Ioi pNeg,
    integral_exp_mul_complex_Ioi mNeg, factored]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp [mNonzero, pNonzero]
  dsimp only [p, m]
  linear_combination -(2 * (ω : ℂ)) * Complex.I_sq

theorem lorentzian_dispersion_roots (w k ω : ℝ) (hw : 0 < w) (hk : k ≠ 0)
    (z : ℂ) :
    ((z + ((w*|k| : ℝ) : ℂ))^2 + (ω : ℂ)^2 = 0 ↔
      z = -((w*|k| : ℝ) : ℂ) + (ω : ℂ)*I ∨ z = -((w*|k| : ℝ) : ℂ) - (ω : ℂ)*I) ∧
    ((z + ((w*|k| : ℝ) : ℂ))^2 + (ω : ℂ)^2 = 0 → z.re < 0) := by
  let a : ℂ := ((w*|k| : ℝ) : ℂ)
  have square : ((ω : ℂ) * I)^2 = -(ω : ℂ)^2 := by rw [mul_pow, I_sq]; ring
  have roots : ((z+a)^2 + (ω : ℂ)^2 = 0) ↔
      (z = -a + (ω : ℂ)*I ∨ z = -a - (ω : ℂ)*I) := by
    rw [eq_neg_iff_add_eq_zero.symm, ← square, sq_eq_sq_iff_eq_or_eq_neg]
    constructor
    · rintro (plus | minus)
      · exact Or.inl (by linear_combination plus)
      · exact Or.inr (by linear_combination minus)
    · rintro (plus | minus)
      · exact Or.inl (by linear_combination plus)
      · exact Or.inr (by linear_combination minus)
  refine ⟨roots, fun root => ?_⟩
  have leftPlane : -(w * |k|) < 0 := neg_lt_zero.mpr (mul_pos hw (abs_pos.mpr hk))
  rcases roots.mp root with shifted | shifted <;> rw [shifted] <;> simpa [a] using leftPlane

end Coelestis.Plasma
