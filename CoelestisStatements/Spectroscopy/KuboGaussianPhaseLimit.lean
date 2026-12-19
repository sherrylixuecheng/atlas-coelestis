import CoelestisStatements.Spectroscopy.KuboRandomPhase
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# SP-13 · Gaussian phase from limits of finite process samples

Finite weighted observations of a Gaussian process have Gaussian laws.
For almost-sure convergence dominated by one square-integrable envelope,
the means, second moments and characteristic functions converge. The
limit characteristic function therefore identifies a Gaussian law,
including zero variance. When quadrature converges to the accumulated
phase, this removes the Gaussian phase assumption from the exponential
Kubo dephasing calculation. Optical response is outside this result.
-/

set_option autoImplicit false

namespace Coelestis.Spectroscopy

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory RealInnerProductSpace

/-- A dominated almost-sure limit of real Gaussian variables is Gaussian. -/
theorem gaussian_law_of_dominated_ae_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℝ) (W M : Ω → ℝ)
    (hY : ∀ n, HasGaussianLaw (Y n) P) (hM : MemLp M 2 P)
    (hbound : ∀ᵐ ω ∂P, ∀ n, ‖Y n ω‖ ≤ ‖M ω‖)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (W ω))) :
    HasGaussianLaw W P := by
  sorry

/-- Any dominated quadrature of a Gaussian process gives a Gaussian integrated phase. -/
theorem kubo_random_phase_gaussian_of_quadrature
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (hX : IsGaussianProcess (fun u ω => X ω u) P) (t : ℝ)
    (nodes : ℕ → Finset ℝ) (weights : ℕ → ℝ → ℝ) (M : Ω → ℝ) (hM : MemLp M 2 P)
    (hbound : ∀ᵐ ω ∂P, ∀ n, ‖∑ u ∈ nodes n, weights n u * X ω u‖ ≤ ‖M ω‖)
    (hquad : ∀ᵐ ω ∂P, Tendsto (fun n => ∑ u ∈ nodes n, weights n u * X ω u)
      atTop (𝓝 (kuboRandomPhase X t ω))) :
    HasGaussianLaw (kuboRandomPhase X t) P := by
  sorry

/-- Kubo's exponential-covariance phase factor for a Gaussian frequency
process with a dominated quadrature of its integrated phase. -/
theorem kubo_gaussian_process_dephasing
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (hX : IsGaussianProcess (fun u ω => X ω u) P)
    (Δ : ℝ) {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t)
    (nodes : ℕ → Finset ℝ) (weights : ℕ → ℝ → ℝ) (M : Ω → ℝ) (hM : MemLp M 2 P)
    (hbound : ∀ᵐ ω ∂P, ∀ n, ‖∑ u ∈ nodes n, weights n u * X ω u‖ ≤ ‖M ω‖)
    (hquad : ∀ᵐ ω ∂P, Tendsto (fun n => ∑ u ∈ nodes n, weights n u * X ω u)
      atTop (𝓝 (kuboRandomPhase X t ω)))
    (hFirst : Integrable (fun p : Ω × ℝ => X p.1 p.2)
      (P.prod (volume.restrict (Icc 0 t))))
    (hPair : Integrable (fun p : Ω × (ℝ × ℝ) => X p.1 p.2.1 * X p.1 p.2.2)
      (P.prod ((volume.restrict (Icc 0 t)).prod (volume.restrict (Icc 0 t)))))
    (hCenter : ∀ u, (∫ ω, X ω u ∂P) = 0)
    (hCov : ∀ u v, (∫ ω, X ω u * X ω v ∂P) = Δ ^ 2 * Real.exp (-|v - u| / τ)) :
    (∫ ω, Complex.exp (Complex.I * (kuboRandomPhase X t ω : ℂ)) ∂P) =
      (Real.exp (-(Δ ^ 2 * τ ^ 2 * (Real.exp (-t / τ) + t / τ - 1))) : ℂ) := by
  sorry

end Coelestis.Spectroscopy
