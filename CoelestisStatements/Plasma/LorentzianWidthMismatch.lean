import CoelestisStatements.Plasma.LorentzianForcedResponse
import CoelestisStatements.Plasma.LorentzianKineticReconstruction

/-!
# Lorentzian linear response for independently chosen velocity widths (PL-101)

A single nonzero spatial Fourier mode evolves about a normalized Lorentzian
equilibrium. The initial perturbation is a scaled normalized Lorentzian
whose width can differ from the equilibrium width. The causal sine kernel
can be integrated exactly against the exponential free-streaming density.
The result contains a separate exponential term with the initial width
and a damped oscillatory term with the equilibrium width. The proof uses
one-dimensional linearized dynamics and nonnegative time.
-/

set_option autoImplicit false
open MeasureTheory Coelestis.Elasticity

namespace Coelestis.Plasma

/-- Response to an initial Lorentzian with streaming rate b about a
Lorentzian equilibrium with streaming rate a. -/
noncomputable def lorentzianWidthResponse (a b ω : ℝ) (C : ℂ) (t : ℝ) : ℂ :=
  let d := a - b
  C * (((d ^ 2 * Real.exp (-b * t) +
    Real.exp (-a * t) * (ω ^ 2 * Real.cos (ω * t) + ω * d * Real.sin (ω * t))) /
      (d ^ 2 + ω ^ 2) : ℝ) : ℂ)

/-- Exact density of a causal Lorentzian memory solution for exponential
free-streaming data. The denominator is positive for nonzero ω. -/
theorem lorentzian_volterra_width_response (ρ : ℝ → ℂ) (a b ω : ℝ) (C : ℂ)
    (hρ : Continuous ρ) (hω : ω ≠ 0)
    (hLaw : ∀ u : ℝ, 0 ≤ u → ρ u = (Real.exp (-b * u) : ℂ) * C +
      ∫ s in (0 : ℝ)..u, (-(ω : ℂ)^2) * ((u-s : ℝ) : ℂ) *
        (Real.exp (-a*(u-s)) : ℂ) * ρ s)
    (t : ℝ) (ht : 0 ≤ t) :
    ρ t = lorentzianWidthResponse a b ω C t := by
  sorry

/-- A classical self-consistent Fourier mode realizes the width-dependent
density at each nonnegative time. Both widths are positive. -/
theorem lorentzian_kinetic_width_response (w w₀ k ω : ℝ) (C : ℂ)
    (hw : 0 < w) (hw₀ : 0 < w₀) (hk : k ≠ 0) (hω : ω ≠ 0) :
    ∃ f : ℝ → ℝ → ℂ, (∀ v, f 0 v = pnLorentzianSlope w₀ v * C) ∧
      (∀ v s : ℝ, 0 ≤ s → HasDerivAt (fun r => f r v)
        ((-(ω : ℂ) ^ 2 / (Complex.I * k)) * (∫ y : ℝ, f s y) *
            lorentzianEquilibriumDerivative w v -
          (Complex.I * k * (v : ℂ)) * f s v) s) ∧
      ∀ t : ℝ, 0 ≤ t → (∫ v : ℝ, f t v) =
        lorentzianWidthResponse (w * |k|) (w₀ * |k|) ω C t := by
  sorry

end Coelestis.Plasma
