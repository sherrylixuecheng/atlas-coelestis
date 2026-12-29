import CoelestisStatements.Plasma.VlasovPhaseSpaceConservation
import CoelestisStatements.Plasma.VlasovMomentBound

/-!
# PL-33 · Velocity moment growth for periodic classical Vlasov transport

Use the Euclidean speed in the velocity coordinates, with unit charge and mass.
A nonnegative classical solution is periodic in position and has locally uniform
compact velocity support. The force is continuous in position and bounded on the
time interval of interest. The weighted transport balance removes both fluxes.
Cauchy–Schwarz bounds the derivative of the regularized speed, and the integrated
Young inequality gives the mass factor in Hölder's estimate. Comparing positive
moment roots and passing to zero regularization includes order one at zero velocity.
The force bound is prescribed. Self-consistent field estimates and existence are open.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Topology

namespace Coelestis.Plasma

/-- The order-m moment of the speed regularized by ε, over one period cell. -/
noncomputable def vlasovSpeedMoment {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (m : ℕ) (ε t : ℝ) : ℝ :=
  ∫ z, (Real.sqrt (ε ^ 2 + ∑ i, z.2 i ^ 2)) ^ m * f t z ∂(vlasovTorusMeasure d)

/-- Differential inequality for the regularized moment, with the mass explicit. -/
theorem vlasov_periodic_speed_moment_rate
    {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (m : ℕ) (A : ℝ)
    (hm : m ≠ 0) (hA : 0 ≤ A)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hE : ∀ t, Continuous (E t))
    (hPer : ∀ t x v i, f t (x + Pi.single i 1, v) = f t (x, v))
    (hVel : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ → f t (x, v) = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (hNonneg : ∀ t z, 0 ≤ f t z)
    (hMass : 0 < ∫ z, f 0 z ∂(vlasovTorusMeasure d))
    (ε t : ℝ) (hε : 0 < ε) (hField : ∀ x, Real.sqrt (∑ i, E t x i ^ 2) ≤ A) :
    DifferentiableAt ℝ (vlasovSpeedMoment f m ε) t ∧
    deriv (vlasovSpeedMoment f m ε) t ≤
      (m : ℝ) * (A * (∫ z, f 0 z ∂(vlasovTorusMeasure d)) ^ (m : ℝ)⁻¹) *
        ((vlasovSpeedMoment f m ε t) ^ (m : ℝ)⁻¹) ^ (m - 1) := by
  sorry

/-- Polynomial propagation of the actual velocity moment, including m = 1. -/
theorem vlasov_periodic_speed_moment_le
    {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (m : ℕ) (A : ℝ)
    (hm : m ≠ 0) (hA : 0 ≤ A)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hE : ∀ t, Continuous (E t))
    (hPer : ∀ t x v i, f t (x + Pi.single i 1, v) = f t (x, v))
    (hVel : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ → f t (x, v) = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (hNonneg : ∀ t z, 0 ≤ f t z)
    (hMass : 0 < ∫ z, f 0 z ∂(vlasovTorusMeasure d))
    (T : ℝ) (hField : ∀ s ∈ Icc 0 T, ∀ x, Real.sqrt (∑ i, E s x i ^ 2) ≤ A)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    vlasovSpeedMoment f m 0 t ≤
      ((vlasovSpeedMoment f m 0 0) ^ (m : ℝ)⁻¹ +
        A * (∫ z, f 0 z ∂(vlasovTorusMeasure d)) ^ (m : ℝ)⁻¹ * t) ^ m := by
  sorry

end Coelestis.Plasma
