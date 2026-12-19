import Mathlib

/-!
# SP-13 · Exponential-covariance dephasing from accumulated random phase

For a centered stationary modulation, use Fubini to compute the variance of
the integrated frequency from its covariance over the observation rectangle.
If the integrated phase is Gaussian, its characteristic function gives the
exact dephasing envelope. Gaussianity of the path integral is explicit here;
the result does not identify linear optical response with a dipole spectrum.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory
namespace Coelestis.Spectroscopy

/-- Accumulated frequency modulation in a sample path over a positive-time window. -/
noncomputable def kuboRandomPhase {Ξ : Type*} (X : Ξ → ℝ → ℝ) (t : ℝ) (ξ : Ξ) : ℝ :=
  ∫ u in Icc 0 t, X ξ u

/-- The exponential covariance integrated over the full observation rectangle. -/
theorem kubo_covariance_rectangle (Δ : ℝ) {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) :
    (∫ u in Icc 0 t, ∫ v in Icc 0 t, Δ ^ 2 * Real.exp (-|v - u| / τ)) =
      2 * (Δ ^ 2 * τ ^ 2 * (Real.exp (-t / τ) + t / τ - 1)) := by
  sorry

/-- The expected random phase factor has the Kubo envelope. The Gaussian
hypothesis specifies the law family of the accumulated phase. Its mean and
variance are calculated from the frequency process. -/
theorem kubo_random_phase_dephasing {Ξ : Type*} [MeasurableSpace Ξ]
    (P : Measure Ξ) [IsProbabilityMeasure P] (X : Ξ → ℝ → ℝ)
    (Δ : ℝ) {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t)
    (hGauss : HasGaussianLaw (kuboRandomPhase X t) P)
    (hFirst : Integrable (fun p : Ξ × ℝ => X p.1 p.2)
      (P.prod (volume.restrict (Icc 0 t))))
    (hPair : Integrable (fun p : Ξ × (ℝ × ℝ) => X p.1 p.2.1 * X p.1 p.2.2)
      (P.prod ((volume.restrict (Icc 0 t)).prod (volume.restrict (Icc 0 t)))))
    (hCenter : ∀ u, (∫ ξ, X ξ u ∂P) = 0)
    (hCov : ∀ u v, (∫ ξ, X ξ u * X ξ v ∂P) = Δ ^ 2 * Real.exp (-|v - u| / τ)) :
    (∫ ξ, Complex.exp (Complex.I * (kuboRandomPhase X t ξ : ℂ)) ∂P) =
      (Real.exp (-(Δ ^ 2 * τ ^ 2 * (Real.exp (-t / τ) + t / τ - 1))) : ℂ) := by
  sorry

end Coelestis.Spectroscopy
