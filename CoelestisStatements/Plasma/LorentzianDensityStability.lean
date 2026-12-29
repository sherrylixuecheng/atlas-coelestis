import CoelestisStatements.Plasma.LorentzianIntegrableDamping
import CoelestisStatements.Plasma.LorentzianKineticReconstruction

/-!
# PL-08 · Stability of the Lorentzian density response in the initial velocity profile

For the causal density response of one linearized spatial Fourier mode, a Lorentzian equilibrium
of positive width gives a sine memory kernel with a decaying exponential envelope. Integrating
that envelope bounds the change in density at time `t` by the change in the free input on
`[0,t]`, times `1 + |ω|(1 − exp(−a t))/a`. The Fourier norm estimate bounds the free input change
by the `L¹` distance between initial velocity profiles. In the kinetic model `a = w |k| > 0`.

This result concerns the explicit density response of the existing linear Lorentzian model.
It does not estimate the full distribution in a velocity norm or cover other equilibria.
Landau's initial-value problem provides the background (1946).
Catalogue id PL-08. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace Coelestis.Plasma

/-- The explicit causal density response from the Lorentzian resolvent formula. -/
noncomputable def lorentzianCausalDensityResponse (a ω : ℝ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  g t - (ω : ℂ) * (∫ s in (0 : ℝ)..t, lorentzianSineKernel a ω (t - s) * g s)

/-- The response has a finite-time Lipschitz constant in the uniform free-input norm. -/
theorem lorentzian_causalDensityResponse_lipschitz (a ω B : ℝ) (ha : 0 < a)
    (g h : ℝ → ℂ) (hg : Continuous g) (hh : Continuous h) (t : ℝ) (ht : 0 ≤ t)
    (hBound : ∀ s ∈ Icc 0 t, ‖g s - h s‖ ≤ B) :
    ‖lorentzianCausalDensityResponse a ω g t - lorentzianCausalDensityResponse a ω h t‖ ≤
      (1 + |ω| * ((1 - Real.exp (-a * t)) / a)) * B := by
  sorry

/-- Integrable initial velocity profiles control the change in the Lorentzian density response. -/
theorem lorentzian_density_response_initial_l1 (f₀ f₁ : ℝ → ℂ) (w k ω : ℝ)
    (hw : 0 < w) (hk : k ≠ 0) (hf₀ : Integrable f₀) (hf₁ : Integrable f₁)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖lorentzianCausalDensityResponse (w * |k|) ω (lorentzianFreeDensity f₀ k) t -
      lorentzianCausalDensityResponse (w * |k|) ω (lorentzianFreeDensity f₁ k) t‖ ≤
      (1 + |ω| * ((1 - Real.exp (-(w * |k|) * t)) / (w * |k|))) * ∫ v, ‖f₀ v - f₁ v‖ := by
  sorry

end Coelestis.Plasma
