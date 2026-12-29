import CoelestisStatements.QuantumFieldTheory.CircleFaddeevPopov

/-!
# Cancellation of a signed Jacobian on a real circle gauge orbit (QF-256)

For a periodic real-valued C¹ gauge function, the signed Jacobian multiplied
by a continuous smearing is the derivative of a primitive evaluated on
the gauge function. Its integral over any full period is zero. For a
measure-preserving circle action, this gives orbit average zero and therefore
a vanishing signed insertion against an invariant observable.

The absolute Jacobian can instead add the two oppositely oriented copies
in the separate two-branch result of `CircleFaddeevPopov`.
-/

set_option autoImplicit false
open MeasureTheory
namespace Coelestis.QuantumFieldTheory

/-- The oriented derivative of the real gauge function along the circle action. -/
noncomputable def circleSignedFPDet {X : Type*} [MeasurableSpace X]
    (act : ℝ → X ≃ᵐ X) (F : X → ℝ) (x : X) : ℝ :=
  deriv (fun t => F (act t x)) 0

/-- A continuous smearing times the signed derivative integrates to zero
over any full period of a real C¹ function. -/
theorem circle_signed_jacobian_period_integral_zero
    (h φ : ℝ → ℝ) (hh : ContDiff ℝ 1 h) (hφ : Continuous φ)
    (T a : ℝ) (hper : Function.Periodic h T) :
    ∫ t in a..a + T, deriv h t * φ (h t) = 0 := by
  sorry

/-- In an invariant integral the signed circle gauge insertion vanishes. -/
theorem circle_signed_faddeev_popov_insertion_zero
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (T : ℝ) (hT : 0 < T) (act : ℝ → X ≃ᵐ X)
    (hadd : ∀ s t x, act (s + t) x = act s (act t x))
    (hper : ∀ t x, act (t + T) x = act t x)
    (hp : ∀ t, MeasurePreserving (act t) μ μ) (f : X → ℝ) (hi : ∀ t x, f (act t x) = f x)
    (F : X → ℝ) (hF : ∀ x, ContDiff ℝ 1 (fun t => F (act t x)))
    (φ : ℝ → ℝ) (hφ : Continuous φ)
    (hint : Integrable (fun p : X × ℝ =>
      f p.1 * (circleSignedFPDet act F (act p.2 p.1) * φ (F (act p.2 p.1)))) (μ.prod (circleHaar T))) :
    ∫ x, f x * (circleSignedFPDet act F x * φ (F x)) ∂μ = 0 := by
  sorry

end Coelestis.QuantumFieldTheory
