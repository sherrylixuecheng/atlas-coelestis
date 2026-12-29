import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Topology

/-!
# QF-229 · Euclidean effective energy of a positive spectral measure

The temporal correlator is the Laplace transform of a supplied Borel
measure on real energies. At times where the exponential tilt is
integrable on a neighborhood, its weighted moments differentiate under
the integral. The effective energy is the logarithmic decay rate. Its
slope is the negative centered variance under the normalized tilt.
Strict negativity is equivalent to the original measure not being
concentrated almost everywhere at one energy, and yields strict decrease
on the interior of the time domain.

The measure is supplied. This temporal statement leaves reconstruction
of the continuum spectral measure from field-theory axioms open.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-- Times with locally integrable Laplace weight, using the moment-generating
function's sign convention at the opposite parameter. -/
def euclideanSpectralTimeDomain (μ : Measure ℝ) : Set ℝ :=
  (fun t : ℝ => -t) ⁻¹' interior (integrableExpSet id μ)

/-- The Laplace-weighted spectral moment of order `k`. Order zero is the correlator. -/
noncomputable def euclideanSpectralMoment (μ : Measure ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∫ E, E ^ k * Real.exp (-t * E) ∂μ

/-- Mean energy under the normalized exponential tilt. -/
noncomputable def euclideanSpectralEffectiveEnergy (μ : Measure ℝ) (t : ℝ) : ℝ :=
  euclideanSpectralMoment μ 1 t / euclideanSpectralMoment μ 0 t

/-- Centered variance under the same normalized tilt. -/
noncomputable def euclideanSpectralVariance (μ : Measure ℝ) (t : ℝ) : ℝ :=
  (∫ E, (E - euclideanSpectralEffectiveEnergy μ t) ^ 2 * Real.exp (-t * E) ∂μ) /
    euclideanSpectralMoment μ 0 t

/-- Differentiating a Laplace-weighted moment yields minus the next moment. -/
theorem euclidean_spectral_moment_hasDerivAt (μ : Measure ℝ) (k : ℕ) {t : ℝ}
    (ht : t ∈ euclideanSpectralTimeDomain μ) :
    HasDerivAt (euclideanSpectralMoment μ k) (-euclideanSpectralMoment μ (k + 1) t) t := by
  sorry

/-- The negative logarithmic derivative of the temporal correlator is the tilted mean energy. -/
theorem euclidean_spectral_effective_energy_log_derivative (μ : Measure ℝ) (hμ : μ ≠ 0)
    {t : ℝ} (ht : t ∈ euclideanSpectralTimeDomain μ) :
    HasDerivAt (fun s => -Real.log (euclideanSpectralMoment μ 0 s))
      (euclideanSpectralEffectiveEnergy μ t) t := by
  sorry

/-- The effective-energy slope is minus the exponentially tilted centered variance. -/
theorem euclidean_spectral_effective_energy_hasDerivAt (μ : Measure ℝ) (hμ : μ ≠ 0)
    {t : ℝ} (ht : t ∈ euclideanSpectralTimeDomain μ) :
    HasDerivAt (euclideanSpectralEffectiveEnergy μ) (-euclideanSpectralVariance μ t) t := by
  sorry

/-- The effective-energy slope is strictly negative exactly when no single energy
has full measure. -/
theorem euclidean_spectral_effective_energy_deriv_neg_iff (μ : Measure ℝ) (hμ : μ ≠ 0)
    {t : ℝ} (ht : t ∈ euclideanSpectralTimeDomain μ) :
    deriv (euclideanSpectralEffectiveEnergy μ) t < 0 ↔ ¬ ∃ c : ℝ, ∀ᵐ E ∂μ, E = c := by
  sorry

/-- An energy measure with no single almost-sure energy gives strict decrease on the
whole open domain of local exponential integrability. -/
theorem euclidean_spectral_effective_energy_strictAntiOn (μ : Measure ℝ) (hμ : μ ≠ 0)
    (hSpread : ¬ ∃ c : ℝ, ∀ᵐ E ∂μ, E = c) :
    StrictAntiOn (euclideanSpectralEffectiveEnergy μ) (euclideanSpectralTimeDomain μ) := by
  sorry

end Coelestis.QuantumFieldTheory
