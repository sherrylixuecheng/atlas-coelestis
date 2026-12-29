import CoelestisStatements.Plasma.VlasovIntegratedFieldMoment

/-!
# PL-15 · Actual velocity moments under an integrated force bound

For a nonnegative measurable density and squared speed, integrability of
the moment regularized at unit speed dominates every nearby regularization.
The moment is therefore continuous as the regularization tends to zero.
On the periodic phase space, continuity and the compact velocity support
of each slice supply the integrable bound. Passing to the limit in the
existing time-dependent field estimate gives a bound on the actual moment.
The classical Vlasov solution and the continuous field envelope are inputs.
This step supplies neither a self-consistent Poisson field estimate nor
global existence.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.Plasma

/-- A single integrable positive regularization controls the limit at zero. -/
theorem vlasov_regularized_moment_tendsto_zero {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (q f : X → ℝ) (m : ℕ)
    (hq : Measurable q) (hf : Measurable f) (hnonneg : ∀ x, 0 ≤ f x)
    (hdom : Integrable (fun x => (Real.sqrt (1 + q x)) ^ m * f x) μ) :
    Tendsto (fun ε : ℝ => ∫ x, (Real.sqrt (ε ^ 2 + q x)) ^ m * f x ∂μ)
      (𝓝 0) (𝓝 (∫ x, (Real.sqrt (q x)) ^ m * f x ∂μ)) := by
  sorry

/-- The actual velocity moment is bounded using the integral of the prescribed
continuous force envelope and the conserved initial mass. -/
theorem vlasov_periodic_speed_moment_le_integrated_field
    {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (m : ℕ) (A : ℝ → ℝ)
    (hm : m ≠ 0) (hA : Continuous A)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hE : ∀ t, Continuous (E t))
    (hPer : ∀ t x v i, f t (x + Pi.single i 1, v) = f t (x, v))
    (hVel : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ → f t (x, v) = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (hNonneg : ∀ t z, 0 ≤ f t z)
    (hMass : 0 < ∫ z, f 0 z ∂(vlasovTorusMeasure d))
    (T : ℝ) (hField : ∀ s ∈ Icc 0 T, ∀ x, Real.sqrt (∑ i, E s x i ^ 2) ≤ A s)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    vlasovSpeedMoment f m 0 t ≤
      ((vlasovSpeedMoment f m 0 0) ^ (m : ℝ)⁻¹ +
        (∫ s in (0 : ℝ)..t, A s) * (∫ z, f 0 z ∂(vlasovTorusMeasure d)) ^ (m : ℝ)⁻¹) ^ m := by
  sorry

end Coelestis.Plasma
