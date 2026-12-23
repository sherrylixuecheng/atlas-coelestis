import Coelestis.ContinuumMechanics.KolmogorovRadialBalance

set_option autoImplicit false

/-!
# Viscous correction to the Kolmogorov four-fifths law (FL-44)

For a stationary homogeneous isotropic model, supply the radial balance with
viscosity ν, constant energy transfer ε and no scale-dependent forcing correction.
The second-order longitudinal structure function has derivative D₂ and the
viscosity-corrected third-order function is continuous at the origin. Integration
gives the finite-viscosity identity. Derivation from the velocity equations and
control of the inertial-range limit require further hypotheses.
-/

namespace Coelestis.ContinuumMechanics

/-- Integrating the viscosity-corrected radial balance gives the exact correction
to the cubic longitudinal structure function. -/
theorem kolmogorov_viscous_correction {S₂ S₃ D₂ : ℝ → ℝ} {ν ε R : ℝ}
    (hR : 0 < R) (hsecond : ∀ r ∈ Set.Ioo 0 R, HasDerivAt S₂ (D₂ r) r)
    (horigin : ContinuousAt (fun r ↦ S₃ r - 6 * ν * D₂ r) 0)
    (hbalance : ∀ r ∈ Set.Ioo 0 R,
      HasDerivAt (fun t ↦ t ^ 4 * (S₃ t - 6 * ν * D₂ t)) (-4 * ε * r ^ 4) r)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 R) :
    S₃ r = 6 * ν * deriv S₂ r - (4 / 5 : ℝ) * ε * r := by
  rw [(hsecond r hr).deriv]
  have h := kolmogorov_four_fifths_of_radial_balance hR horigin hbalance hr
  linarith

end Coelestis.ContinuumMechanics
