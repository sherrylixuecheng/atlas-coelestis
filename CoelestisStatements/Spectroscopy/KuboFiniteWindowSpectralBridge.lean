import CoelestisStatements.Spectroscopy.KuboParentAssembly

/-!
# SP-13 · Finite-window Kubo spectral bridge

Kubo's linear-response route (R. Kubo, *J. Phys. Soc. Jpn.* 12 (1957),
570--586, doi:10.1143/JPSJ.12.570) identifies the stationary dipole
correlator as the response kernel.  This statement records the exact finite-
window bridge: under stationarity and joint integrability, the expected squared
finite-window response is the triangular lag integral of that kernel.  The
continuum Fourier limit is supplied separately by `kubo_relaxation_line_shape`.
-/
set_option autoImplicit false
open MeasureTheory Set
open Complex
open scoped ComplexConjugate Topology FourierTransform
namespace Coelestis.Spectroscopy

theorem kubo_finite_window_spectral_bridge
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (ω₀ ν Δ τ T : ℝ)
    (hJoint : Integrable (fun p : Ω × (ℝ × ℝ) =>
      demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.1 *
        conj (demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.2))
      (P.prod ((volume.restrict (Icc 0 T)).prod
        (volume.restrict (Icc 0 T)))))
    (hStationary : ∀ t s, (∫ ω, kuboPhaseDipole X ω₀ ω t *
      conj (kuboPhaseDipole X ω₀ ω s) ∂P) = kuboCovarianceKernel ω₀ Δ τ (t - s)) :
    (∫ ω, (↑(‖∫ t in Icc 0 T,
      demodulatedDipole (kuboPhaseDipole X ω₀) ν ω t‖ ^ 2) : ℂ) ∂P) =
      ∫ u : ℝ, (↑(max (T - |u|) 0) : ℂ) *
        (dipolePeriodogramPhase ν u * kuboCovarianceKernel ω₀ Δ τ u) := by
  exact stationary_expected_periodogram_lag P (kuboPhaseDipole X ω₀)
    (kuboCovarianceKernel ω₀ Δ τ) ν T hJoint hStationary

end Coelestis.Spectroscopy
