import CoelestisStatements.Plasma.LorentzianForcedResponse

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
  sorry

theorem lorentzian_dispersion_roots (w k ω : ℝ) (hw : 0 < w) (hk : k ≠ 0)
    (z : ℂ) :
    ((z + ((w*|k| : ℝ) : ℂ))^2 + (ω : ℂ)^2 = 0 ↔
      z = -((w*|k| : ℝ) : ℂ) + (ω : ℂ)*I ∨ z = -((w*|k| : ℝ) : ℂ) - (ω : ℂ)*I) ∧
    ((z + ((w*|k| : ℝ) : ℂ))^2 + (ω : ℂ)^2 = 0 → z.re < 0) := by
  sorry

end Coelestis.Plasma
