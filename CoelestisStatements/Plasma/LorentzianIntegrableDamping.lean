import CoelestisStatements.Plasma.LorentzianForcedResponse

/-!
# PL-08 · Density damping for arbitrary L¹ velocity perturbations

The causal sine kernel is integrable when a > 0. Its convolution with
any bounded continuous input decaying at +∞ also decays there. Free
streaming supplies such an input for every integrable initial velocity
profile by Riemann–Lebesgue. The kinetic conclusion is for a classical
mode in a Lorentzian equilibrium, without a prescribed shape or rate
of decay of the perturbation. Existence of the kinetic solution is not
asserted.
-/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped FourierTransform Topology
namespace Coelestis.Plasma

theorem lorentzian_sine_memory_decay (a ω B : ℝ) (ha : 0 < a)
    (g : ℝ → ℂ) (hg : Continuous g) (hb : ∀ t, ‖g t‖ ≤ B)
    (hlim : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun t => ∫ s in (0 : ℝ)..t, lorentzianSineKernel a ω (t-s) * g s)
      atTop (𝓝 0) := by
  sorry

theorem lorentzian_free_fourier (f : ℝ → ℂ) (k t : ℝ) :
    lorentzianFreeDensity f k t = 𝓕 f (k / (2*Real.pi) * t) := by
  sorry

theorem lorentzian_free_vanishes (f : ℝ → ℂ) (k : ℝ) (hk : k ≠ 0) :
    Tendsto (lorentzianFreeDensity f k) atTop (𝓝 0) := by
  sorry

/-- At unit frequency the previously evaluated transform is nonzero.
Thus its integrand is integrable, and the phase has norm one. -/
theorem lorentzian_derivative_integrable (w : ℝ) (hw : 0 < w) :
    Integrable (lorentzianEquilibriumDerivative w) := by
  sorry

theorem lorentzian_integrable_data_damping (f : ℝ → ℝ → ℂ) (w k ω : ℝ)
    (hw : 0 < w) (hk : k ≠ 0) (h₀ : Integrable (f 0))
    (hρ : Continuous (fun s : ℝ => ∫ v : ℝ, f s v))
    (hODE : ∀ v : ℝ, ∀ s : ℝ, 0 ≤ s →
      HasDerivAt (fun r => f r v)
        ((-(ω : ℂ) ^ 2 / (Complex.I * k)) * (∫ y : ℝ, f s y) *
            lorentzianEquilibriumDerivative w v -
          (Complex.I * k * (v : ℂ)) * f s v) s) :
    Tendsto (fun t => ∫ v : ℝ, f t v) atTop (𝓝 0) := by
  sorry

end Coelestis.Plasma
