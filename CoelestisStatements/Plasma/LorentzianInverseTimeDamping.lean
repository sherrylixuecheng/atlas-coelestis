import CoelestisStatements.Plasma.LorentzianDensityStability
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-!
# PL-08 · Inverse-time damping with one integrable velocity derivative

A positive-width Lorentzian equilibrium gives an exponentially bounded
causal sine resolvent. On the positive time axis the weighted response
with weight 1+t is controlled by the same weighted free input and the
first time moment of the exponential kernel. The Fourier derivative
identity supplies the required input bound if the initial velocity
profile is differentiable and both the profile and its derivative are
integrable. The result is for the existing explicit linear density
response of a single nonzero spatial mode. Other equilibria, nonlinear
damping and decay of the full velocity distribution are separate.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped FourierTransform

namespace Coelestis.Plasma

/-- The sine resolvent preserves the inverse-time free-density bound. -/
theorem lorentzian_causal_density_inverse_time (a ω B : ℝ) (ha : 0 < a) (hB : 0 ≤ B)
    (g : ℝ → ℂ) (hg : Continuous g) (t : ℝ) (ht : 0 ≤ t)
    (hInput : ∀ s ∈ Icc 0 t, (1 + s) * ‖g s‖ ≤ B) :
    (1 + t) * ‖lorentzianCausalDensityResponse a ω g t‖ ≤
      (1 + |ω| * (1 / a + 1 / a ^ 2)) * B := by
  sorry

/-- One integrable velocity derivative gives an explicit inverse-time
bound on the free-streaming density of a nonzero spatial Fourier mode. -/
theorem lorentzian_free_density_inverse_time (f : ℝ → ℂ) (k t : ℝ)
    (hk : k ≠ 0) (ht : 0 ≤ t) (hf : Integrable f) (hd : Differentiable ℝ f)
    (hdf : Integrable (deriv f)) :
    (1 + t) * ‖lorentzianFreeDensity f k t‖ ≤
      (∫ v, ‖f v‖) + (∫ v, ‖deriv f v‖) / |k| := by
  sorry

/-- Algebraic density damping for the explicit linear Lorentzian response. -/
theorem lorentzian_density_inverse_time (f : ℝ → ℂ) (w k ω t : ℝ)
    (hw : 0 < w) (hk : k ≠ 0) (ht : 0 ≤ t)
    (hf : Integrable f) (hd : Differentiable ℝ f) (hdf : Integrable (deriv f)) :
    let a := w * |k|
    (1 + t) * ‖lorentzianCausalDensityResponse a ω (lorentzianFreeDensity f k) t‖ ≤
      (1 + |ω| * (1 / a + 1 / a ^ 2)) *
        ((∫ v, ‖f v‖) + (∫ v, ‖deriv f v‖) / |k|) := by
  sorry

end Coelestis.Plasma
