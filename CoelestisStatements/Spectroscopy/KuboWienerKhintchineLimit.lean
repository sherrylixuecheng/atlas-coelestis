import CoelestisStatements.Spectroscopy.KuboDipoleCorrelation
import CoelestisStatements.Spectroscopy.RectangularLagReduction
import Mathlib

/-!
# SP-13 · Kubo line shape from explicit covariance and finite-window Fubini

This restricted assembly applies the stationary periodogram limit to the
phase-modulated dipole. The L1 covariance, finite-window joint integrability,
and stationarity assumptions remain explicit. Gaussian phase hypotheses alone
do not supply these analytic conditions.
-/

set_option autoImplicit false
open Complex MeasureTheory Set Filter
open scoped ComplexConjugate Topology FourierTransform
namespace Coelestis.Spectroscopy

theorem kubo_wiener_khinchin_limit
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (ω₀ ν : ℝ) (C : ℝ → ℂ)
    (hC : Integrable C)
    (hJoint : ∀ n : ℕ, Integrable (fun p : Ω × (ℝ × ℝ) =>
      demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.1 *
        conj (demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.2))
      (P.prod ((volume.restrict (Icc 0 ((n : ℝ) + 1))).prod
        (volume.restrict (Icc 0 ((n : ℝ) + 1))))))
    (hStationary : ∀ t s, (∫ ω, kuboPhaseDipole X ω₀ ω t *
      conj (kuboPhaseDipole X ω₀ ω s) ∂P) = C (t - s)) :
    Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ) •
      (∫ ω, (↑(‖∫ t in Icc 0 ((n : ℝ) + 1),
        demodulatedDipole (kuboPhaseDipole X ω₀) ν ω t‖ ^ 2) : ℂ) ∂P))
      atTop (𝓝 (𝓕 C ν)) := by
  exact stationary_expected_periodogram_limit P (kuboPhaseDipole X ω₀) C ν hC hJoint hStationary

end Coelestis.Spectroscopy
