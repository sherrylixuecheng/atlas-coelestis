import Coelestis.Plasma.LorentzianWidthScattering

/-!
# Scattering for widths one and two

For unit wave number, unit plasma frequency, and nonzero initial
amplitude, the self-consistent two-width mode has an integrable limiting
velocity profile and an L¹ error at time one bounded at the slower rate.
-/

set_option autoImplicit false
open MeasureTheory Coelestis.Elasticity

namespace Coelestis.Plasma

example :
    let ρ := lorentzianWidthResponse 1 2 1 1
    let fLimit := lorentzianScatteringProfile (pnLorentzianSlope 2) ρ 1 1 1
    ∃ f : ℝ → ℝ → ℂ, (∀ v, f 0 v = pnLorentzianSlope 2 v) ∧ Integrable fLimit ∧
      (∫ v : ℝ, ‖Complex.exp (Complex.I * v) * f 1 v - fLimit v‖) ≤
        2 * Real.exp (-1) * (∫ v : ℝ, ‖-(1 : ℂ) / Complex.I * lorentzianEquilibriumDerivative 1 v‖) := by
  obtain ⟨f, hInitial, _, _, hState, hBound⟩ :=
    lorentzian_kinetic_width_scattering 1 2 1 1 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  refine ⟨f, fun v => by simpa using hInitial v, ?_, ?_⟩
  · simpa using hState
  · simpa [min_def] using (hBound.1 1 (by norm_num)).2

end Coelestis.Plasma
