import CoelestisStatements.Plasma.VlasovPeriodicMomentGrowth
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# PL-33 · Moment comparison with a time-dependent field envelope

A continuous upper bound for the force can vary with time. The positive moment root grows
by at most the integral of this bound after including the conserved mass factor. For the
periodic classical Vlasov model, the existing pointwise moment-rate theorem gives this
estimate for each positive speed regularization. The mass is positive and the velocity
support is locally uniformly compact.

This comparison supplies an integrated field bound, with no estimate of the self-consistent
Poisson force. The unregularized time-dependent estimate and existence are outside its scope.
The background moment method is due to Lions and Perthame (1991), DOI `10.1007/BF01232273`.
Catalogue id PL-33. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace Coelestis.Plasma

/-- Integrate a time-dependent derivative bound on the positive moment root. -/
theorem vlasov_moment_le_pow_of_integrated_rate
    (m : ℕ) (T : ℝ) (A U U' : ℝ → ℝ) (hm : m ≠ 0) (hA : Continuous A)
    (hU : ∀ s ∈ Icc 0 T, 0 < U s)
    (hd : ∀ s ∈ Icc 0 T, HasDerivAt U (U' s) s)
    (hRate : ∀ s ∈ Icc 0 T, deriv (fun r => U r ^ m) s ≤
      (m : ℝ) * A s * U s ^ (m - 1))
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    U t ^ m ≤ (U 0 + ∫ s in (0 : ℝ)..t, A s) ^ m := by
  sorry

/-- The regularized periodic velocity moment grows with the integral of the force envelope. -/
theorem vlasov_periodic_regularized_moment_le_integrated_field
    {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (m : ℕ) (A : ℝ → ℝ)
    (hm : m ≠ 0) (hA : Continuous A)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hE : ∀ t, Continuous (E t))
    (hPer : ∀ t x v i, f t (x + Pi.single i 1, v) = f t (x, v))
    (hVel : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ → f t (x, v) = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (hNonneg : ∀ t z, 0 ≤ f t z)
    (hMass : 0 < ∫ z, f 0 z ∂(vlasovTorusMeasure d))
    (ε : ℝ) (hε : 0 < ε) (T : ℝ)
    (hField : ∀ s ∈ Icc 0 T, ∀ x, Real.sqrt (∑ i, E s x i ^ 2) ≤ A s)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    vlasovSpeedMoment f m ε t ≤
      ((vlasovSpeedMoment f m ε 0) ^ (m : ℝ)⁻¹ +
        (∫ s in (0 : ℝ)..t, A s) * (∫ z, f 0 z ∂(vlasovTorusMeasure d)) ^ (m : ℝ)⁻¹) ^ m := by
  sorry

end Coelestis.Plasma
