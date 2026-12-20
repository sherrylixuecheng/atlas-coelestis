import CoelestisStatements.Spectroscopy.KuboWienerKhintchineLimit

/-!
# SP-13 · Explicit Kubo relaxation envelope and line shape

For an already-integrable stationary Kubo covariance kernel, the carrier
factor and real relaxation envelope are displayed explicitly. The finite-
window joint integrability and stationarity assumptions remain hypotheses.
-/

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ComplexConjugate Topology FourierTransform
namespace Coelestis.Spectroscopy

noncomputable def kuboRelaxationEnvelope (Δ τ u : ℝ) : ℂ :=
  (Real.exp (-(Δ ^ 2 * τ ^ 2 *
    (Real.exp (-|u| / τ) + |u| / τ - 1))) : ℂ)

noncomputable def kuboCovarianceKernel (ω₀ Δ τ u : ℝ) : ℂ :=
  Complex.exp (Complex.I * (↑(ω₀ * u) : ℂ)) * kuboRelaxationEnvelope Δ τ u

theorem kubo_relaxation_line_shape
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (ω₀ ν Δ τ : ℝ)
    (hC : Integrable (kuboCovarianceKernel ω₀ Δ τ))
    (hJoint : ∀ n : ℕ, Integrable (fun p : Ω × (ℝ × ℝ) =>
      demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.1 *
        conj (demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.2))
      (P.prod ((volume.restrict (Icc 0 ((n : ℝ) + 1))).prod
        (volume.restrict (Icc 0 ((n : ℝ) + 1))))))
    (hStationary : ∀ t s, (∫ ω, kuboPhaseDipole X ω₀ ω t *
      conj (kuboPhaseDipole X ω₀ ω s) ∂P) = kuboCovarianceKernel ω₀ Δ τ (t - s)) :
    Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ) •
      (∫ ω, (↑(‖∫ t in Icc 0 ((n : ℝ) + 1),
        demodulatedDipole (kuboPhaseDipole X ω₀) ν ω t‖ ^ 2) : ℂ) ∂P))
      atTop (𝓝 (𝓕 (kuboCovarianceKernel ω₀ Δ τ) ν)) := by
  exact kubo_wiener_khinchin_limit P X ω₀ ν (kuboCovarianceKernel ω₀ Δ τ)
    hC hJoint hStationary

end Coelestis.Spectroscopy
