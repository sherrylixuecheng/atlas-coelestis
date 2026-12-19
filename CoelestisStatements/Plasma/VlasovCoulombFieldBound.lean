import CoelestisStatements.Plasma.VlasovCoulombKernelMoment
import CoelestisStatements.Plasma.VlasovPoissonFieldSplit

/-!
# PL-15 · Actual Coulomb field of a bounded integrable spatial density

Coordinates are centered at the evaluation point. The three-dimensional
kernel x/‖x‖³ has norm ‖x‖⁻² with the origin set to zero. The exact
near-ball kernel integral and the off-ball supremum prove integrability
of the vector integrand and then the near/far estimate for the field
(without the conventional factor 1/(4π)). Choosing the cutoff radius
balances the density and mass terms. These are spatial estimates for
a fixed time slice.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory Metric Set Filter

/-- Coulomb kernel in coordinates centered at the evaluation point. -/
noncomputable def vlasovCoulombKernel (x : VlasovVelocity3) : VlasovVelocity3 :=
  (‖x‖ ^ 3)⁻¹ • x

/-- The exact norm of the Coulomb kernel, including its assigned value at zero. -/
theorem vlasov_coulomb_kernel_norm (x : VlasovVelocity3) :
    ‖vlasovCoulombKernel x‖ = (‖x‖ ^ 2)⁻¹ := by
  sorry

/-- A bounded positive density has an absolutely integrable Coulomb field integrand. -/
theorem vlasov_coulomb_field_bound (ρ : VlasovVelocity3 → ℝ) (M R : ℝ)
    (hM : 0 ≤ M) (hR : 0 < R) (hρ : ∀ x, 0 ≤ ρ x) (hBound : ∀ x, ρ x ≤ M)
    (hMass : Integrable ρ) :
    Integrable (fun x => ρ x • vlasovCoulombKernel x) ∧
      ‖∫ x, ρ x • vlasovCoulombKernel x‖ ≤
        M * (4 * Real.pi) * R + (∫ x, ρ x) / R ^ 2 := by
  sorry

/-- Balancing the two pieces yields the cubic density–mass field estimate. -/
theorem vlasov_coulomb_field_interpolation (ρ : VlasovVelocity3 → ℝ) (M : ℝ)
    (hM : 0 < M) (hρ : ∀ x, 0 ≤ ρ x) (hBound : ∀ x, ρ x ≤ M)
    (hMass : Integrable ρ) (hMassPos : 0 < ∫ x, ρ x) :
    ‖∫ x, ρ x • vlasovCoulombKernel x‖ ^ 3 ≤
      8 * (4 * Real.pi * M) ^ 2 * (∫ x, ρ x) := by
  sorry

end Coelestis.Plasma
