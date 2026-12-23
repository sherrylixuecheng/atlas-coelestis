import Mathlib
import CoelestisStatements.Spectroscopy.StationaryPeriodogram
import CoelestisStatements.Spectroscopy.DipoleWindowLimit

/-!
# SP-13 · Rectangular window reduces to triangular lag weight

Translate one time coordinate by the other and use Fubini. At fixed lag u,
the length of the overlap of the two observation intervals is max(0,T−|u|).
This gives the exact unnormalized triangular window used by the periodogram.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ComplexConjugate FourierTransform Topology

namespace Coelestis.Spectroscopy

/-- The two observations at s and u+s both lie in the rectangular window. -/
theorem rectangular_lag_overlap_volume (T u : ℝ) :
    volume.real {s : ℝ | s ∈ Icc 0 T ∧ u + s ∈ Icc 0 T} = max (T - |u|) 0 := by
  sorry

/-- The integral of a lag kernel over a rectangular observation window
is its integral against the triangular overlap length. -/
theorem rectangular_lag_integral (T : ℝ) (g : ℝ → ℂ)
    (hJoint : Integrable (fun p : ℝ × ℝ =>
      ({s : ℝ | s ∈ Icc 0 T ∧ p.2 + s ∈ Icc 0 T}).indicator (fun _ => g p.2) p.1)
      ((volume : Measure ℝ).prod volume)) :
    (∫ s in Icc 0 T, ∫ t in Icc 0 T, g (t - s)) =
      ∫ u : ℝ, (↑(max (T - |u|) 0) : ℂ) * g u := by
  sorry

/-- The expected finite-window periodogram has the triangular lag representation.
Integrability on the sheared domain follows from measure preservation rather
than adding a second joint integrability hypothesis. -/
theorem stationary_expected_periodogram_lag {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : Ω → ℝ → ℂ) (C : ℝ → ℂ)
    (ν T : ℝ)
    (hJoint : Integrable (fun p : Ω × (ℝ × ℝ) =>
      demodulatedDipole D ν p.1 p.2.1 * conj (demodulatedDipole D ν p.1 p.2.2))
      (P.prod ((volume.restrict (Icc 0 T)).prod (volume.restrict (Icc 0 T)))))
    (hStationary : ∀ t s, (∫ ω, D ω t * conj (D ω s) ∂P) = C (t - s)) :
    (∫ ω, (↑(‖∫ t in Icc 0 T, demodulatedDipole D ν ω t‖ ^ 2) : ℂ) ∂P) =
      ∫ u : ℝ, (↑(max (T - |u|) 0) : ℂ) * (dipolePeriodogramPhase ν u * C u) := by
  sorry

/-- Integrable stationary covariance gives the infinite-record Fourier spectrum
from normalized expected periodograms of durations n+1. -/
theorem stationary_expected_periodogram_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : Ω → ℝ → ℂ) (C : ℝ → ℂ)
    (ν : ℝ) (hC : Integrable C)
    (hJoint : ∀ n : ℕ, Integrable (fun p : Ω × (ℝ × ℝ) =>
      demodulatedDipole D ν p.1 p.2.1 * conj (demodulatedDipole D ν p.1 p.2.2))
      (P.prod ((volume.restrict (Icc 0 ((n : ℝ) + 1))).prod
        (volume.restrict (Icc 0 ((n : ℝ) + 1))))))
    (hStationary : ∀ t s, (∫ ω, D ω t * conj (D ω s) ∂P) = C (t - s)) :
    Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ) •
      (∫ ω, (↑(‖∫ t in Icc 0 ((n : ℝ) + 1), demodulatedDipole D ν ω t‖ ^ 2) : ℂ) ∂P))
      atTop (𝓝 (𝓕 C ν)) := by
  sorry

/-- The triangular overlap weight is nonnegative. -/
theorem rectangular_lag_overlap_volume_nonneg (T u : ℝ) :
    0 ≤ volume.real {s : ℝ | s ∈ Icc 0 T ∧ u + s ∈ Icc 0 T} := by
  sorry

end Coelestis.Spectroscopy
