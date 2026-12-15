import CoelestisStatements.Spectroscopy.KramersKronig

/-!
# SP-08 · Kramers–Kronig relations for a decaying analytic response

The response is holomorphic in the open upper half-plane, continuous on the closed
upper half-plane and complex differentiable at the observation frequency. It decays
uniformly at infinity in the closed upper half-plane. The Fourier convention is
`exp(+iωt)`; the outer and inner symmetric cutoffs have independent limits.

Subtract a lower-half-plane pole matching the boundary value at the observation
frequency. The resulting Cauchy quotient extends continuously at that frequency.
The Cauchy–Goursat theorem on expanding rectangles makes its real-axis integral
tend to zero. The remaining pole contributes the known principal value (SP-16).
-/

namespace Coelestis.Spectroscopy

open Complex Filter Topology MeasureTheory Set

/-- The complex boundary Cauchy principal value for a decaying upper-half-plane response. -/
theorem analytic_kramersKronig (χ : ℂ → ℂ) (ω : ℝ)
    (hCont : ContinuousOn χ {z | 0 ≤ z.im})
    (hDiff : DifferentiableOn ℂ χ {z | 0 < z.im})
    (hBoundary : DifferentiableAt ℂ χ (ω : ℂ))
    (hDecay : ∀ δ > 0, ∃ B : ℝ, ∀ z : ℂ, 0 ≤ z.im → B ≤ ‖z‖ → ‖χ z‖ ≤ δ) :
    Tendsto (fun p : ℝ × ℝ => dispersionCutoff (fun x => χ x) ω p.1 p.2)
      (atTop ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (I * (Real.pi : ℂ) * χ ω)) := by
  sorry

/-- The two real dispersion relations for the absorptive and dispersive components. -/
theorem analytic_kramersKronig_components (χ : ℂ → ℂ) (ω : ℝ)
    (hCont : ContinuousOn χ {z | 0 ≤ z.im})
    (hDiff : DifferentiableOn ℂ χ {z | 0 < z.im})
    (hBoundary : DifferentiableAt ℂ χ (ω : ℂ))
    (hDecay : ∀ δ > 0, ∃ B : ℝ, ∀ z : ℂ, 0 ≤ z.im → B ≤ ‖z‖ → ‖χ z‖ ≤ δ) :
    Tendsto (fun (p : ℝ × ℝ) => (dispersionCutoff (fun x => χ x) ω p.1 p.2).im)
        (atTop ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (Real.pi * (χ ω).re)) ∧
      Tendsto (fun (p : ℝ × ℝ) => (dispersionCutoff (fun x => χ x) ω p.1 p.2).re)
        (atTop ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (-Real.pi * (χ ω).im)) := by
  sorry

end Coelestis.Spectroscopy
