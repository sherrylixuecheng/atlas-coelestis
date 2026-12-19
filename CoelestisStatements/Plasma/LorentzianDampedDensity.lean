import CoelestisStatements.Plasma.LorentzianKineticVolterra

/-!
# PL-08 · Damped charge density for an equilibrium-shaped perturbation

The explicit Lorentzian memory law is solved on the positive time axis.
An integrating factor removes the exponential kernel, and integration by
parts expresses the remaining memory through a repeated primitive. The
rescaled equation is an oscillator, whose zero-data difference from the
cosine solution vanishes by two first-order integrating factors. The
kinetic specialization uses initial velocity data proportional to the
normalized Lorentzian. General initial perturbations and well-posedness
are separate problems.
-/

set_option autoImplicit false

open MeasureTheory Set Coelestis.Elasticity

namespace Coelestis.Plasma

/-- The complex Lorentzian Volterra equation with exponentially streaming
initial data has the exact damped cosine response for nonnegative times. -/
theorem lorentzian_volterra_density (ρ : ℝ → ℂ) (a ω : ℝ) (C : ℂ)
    (hCont : Continuous ρ) (hω : ω ≠ 0)
    (hLaw : ∀ t : ℝ, 0 ≤ t →
      ρ t = (Real.exp (-a * t) : ℂ) * C +
        ∫ s in (0 : ℝ)..t, (-(ω : ℂ) ^ 2) * ((t - s : ℝ) : ℂ) *
          (Real.exp (-a * (t - s)) : ℂ) * ρ s)
    (t : ℝ) (ht : 0 ≤ t) :
    ρ t = (Real.exp (-a * t) : ℂ) * C * (Real.cos (ω * t) : ℂ) := by
  sorry

/-- The kinetic equation with initial perturbation proportional to the
Lorentzian gives the exact positive-time density and its exponential envelope. -/
theorem lorentzian_kinetic_density_damping (f : ℝ → ℝ → ℂ) (w k ω : ℝ) (C : ℂ)
    (hw : 0 < w) (hk : k ≠ 0) (hω : ω ≠ 0)
    (hInitial : ∀ v : ℝ, f 0 v = pnLorentzianSlope w v * C)
    (hρ : Continuous (fun s : ℝ => ∫ v : ℝ, f s v))
    (hODE : ∀ v s : ℝ, 0 ≤ s →
      HasDerivAt (fun r => f r v)
        ((-(ω : ℂ) ^ 2 / (Complex.I * k)) * (∫ y : ℝ, f s y) *
            lorentzianEquilibriumDerivative w v -
          (Complex.I * k * (v : ℂ)) * f s v) s)
    (hFree : ∀ t : ℝ, 0 ≤ t → Integrable (fun v : ℝ =>
      Complex.exp (-(Complex.I * k * t) * (v : ℂ)) * f 0 v))
    (hMixed : ∀ t : ℝ, 0 ≤ t → Integrable
      (fun p : ℝ × ℝ => Complex.exp (-(Complex.I * k * ((t - p.1 : ℝ) : ℂ)) * (p.2 : ℂ)) *
        ((-(ω : ℂ) ^ 2 / (Complex.I * k)) * (∫ v : ℝ, f p.1 v) *
          lorentzianEquilibriumDerivative w p.2))
      ((volume.restrict (uIoc 0 t)).prod volume))
    (t : ℝ) (ht : 0 ≤ t) :
    (∫ v : ℝ, f t v) =
      (Real.exp (-(w * |k|) * t) : ℂ) * C * (Real.cos (ω * t) : ℂ) ∧
    ‖∫ v : ℝ, f t v‖ ≤ Real.exp (-(w * |k|) * t) * ‖C‖ := by
  sorry

end Coelestis.Plasma
