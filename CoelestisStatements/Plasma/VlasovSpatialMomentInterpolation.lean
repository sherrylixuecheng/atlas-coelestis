import CoelestisStatements.Plasma.VlasovCoulombKernelMoment

/-!
# PL-15 · Lions–Perthame spatial moment interpolation

At each spatial point, balance the bounded phase-space density contribution
in a velocity ball against the tail controlled by the mth velocity moment.
The resulting density bound has the moment exponent 3/(m+3). Integrating
its power (m+3)/3 converts an integrable spatial moment into an integral
bound on the density power. Positivity of each moment is needed only in
the radius choice. The kinetic evolution of the full moment is a separate step.
-/

set_option autoImplicit false
namespace Coelestis.Plasma

open MeasureTheory Filter

/-- A pointwise density power is bounded linearly by the local velocity moment. -/
theorem vlasov_density_power_le_local_moment (f : VlasovVelocity3 → ℝ) (M : ℝ)
    (m : ℕ) (hM : 0 < M) (hf0 : ∀ v, 0 ≤ f v) (hfM : ∀ v, f v ≤ M)
    (hf : Integrable f) (hm : Integrable (fun v => ‖v‖ ^ m * f v))
    (hmPos : 0 < ∫ v, ‖v‖ ^ m * f v) :
    (∫ v, f v) ^ (((m : ℝ) + 3) / 3) ≤
      (2 * (4 * Real.pi / 3) * M) ^ (((m : ℝ) + 3) / 3) *
        ((∫ v, ‖v‖ ^ m * f v) / ((4 * Real.pi / 3) * M)) := by
  sorry

/-- Integrating the interpolation bound yields control of the full density power. -/
theorem vlasov_spatial_density_power_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ρ J : X → ℝ) (p A : ℝ) (hA : 0 ≤ A)
    (hJ : Integrable J μ) (hρ : AEStronglyMeasurable (fun x => ρ x ^ p) μ)
    (hNonneg : ∀ᵐ x ∂μ, 0 ≤ ρ x) (hBound : ∀ᵐ x ∂μ, ρ x ^ p ≤ A * J x) :
    Integrable (fun x => ρ x ^ p) μ ∧
      (∫ x, ρ x ^ p ∂μ) ≤ A * ∫ x, J x ∂μ := by
  sorry

end Coelestis.Plasma
