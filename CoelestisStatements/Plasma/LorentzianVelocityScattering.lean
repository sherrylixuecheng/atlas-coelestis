import CoelestisStatements.Plasma.LorentzianKineticReconstruction
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Velocity-profile scattering for a reconstructed linear Lorentzian mode (PL-104)

For a positive Lorentzian equilibrium width and a continuous density
history integrable over forward time, the Duhamel-reconstructed Fourier
mode converges in the free-streaming frame in velocity L¹. Extending the
Duhamel integral to infinity defines the limit. The velocity integral of
the absolute error is bounded by the forward density tail times the
velocity L¹ norm of the fixed forcing coefficient. A self-consistent
density can be used whenever it meets the stated time integrability.
-/

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace Coelestis.Plasma

/-- The forward scattering profile obtained by integrating the density
forcing in the free-streaming frame. -/
noncomputable def lorentzianScatteringProfile
    (f₀ ρ : ℝ → ℂ) (w k ω v : ℝ) : ℂ :=
  f₀ v + (∫ s in Ioi (0 : ℝ), Complex.exp (Complex.I * k * s * v) * ρ s) *
    ((-(ω : ℂ) ^ 2 / (Complex.I * k)) * lorentzianEquilibriumDerivative w v)

/-- In the free-streaming frame the difference from the limit is exactly
the negative unaccumulated Duhamel forcing. -/
theorem lorentzian_rotated_mode_tail (f₀ ρ : ℝ → ℂ) (w k ω : ℝ)
    (hρ : Continuous ρ) (hDensity : IntegrableOn ρ (Ioi 0))
    (t v : ℝ) (ht : 0 ≤ t) :
    Complex.exp (Complex.I * k * t * v) * lorentzianKineticMode f₀ ρ w k ω t v -
      lorentzianScatteringProfile f₀ ρ w k ω v =
        -(∫ s in Ioi t, Complex.exp (Complex.I * k * s * v) * ρ s) *
          ((-(ω : ℂ) ^ 2 / (Complex.I * k)) * lorentzianEquilibriumDerivative w v) := by
  sorry

/-- The limit profile is integrable. Its L¹ error relative to the rotated
mode is at most the density tail times the L¹ norm of the velocity forcing
coefficient, so the error tends to zero. -/
theorem lorentzian_velocity_scattering (f₀ ρ : ℝ → ℂ) (w k ω : ℝ)
    (hw : 0 < w) (hρ : Continuous ρ)
    (hInitial : Integrable f₀) (hDensity : IntegrableOn ρ (Ioi 0)) :
    let E := fun (t v : ℝ) =>
      Complex.exp (Complex.I * k * t * v) * lorentzianKineticMode f₀ ρ w k ω t v -
        lorentzianScatteringProfile f₀ ρ w k ω v
    Integrable (lorentzianScatteringProfile f₀ ρ w k ω) ∧
    (∀ t : ℝ, 0 ≤ t → Integrable (E t) ∧
      (∫ v : ℝ, ‖E t v‖) ≤ (∫ s in Ioi t, ‖ρ s‖) *
        (∫ v : ℝ, ‖(-(ω : ℂ) ^ 2 / (Complex.I * k)) * lorentzianEquilibriumDerivative w v‖)) ∧
    Tendsto (fun t => ∫ v : ℝ, ‖E t v‖) atTop (𝓝 0) := by
  sorry

end Coelestis.Plasma
