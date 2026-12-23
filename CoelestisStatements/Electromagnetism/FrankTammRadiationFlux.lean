import CoelestisStatements.Electromagnetism.CherenkovFiniteTrack
import CoelestisStatements.Electromagnetism.CherenkovLongTrack
import CoelestisStatements.Electromagnetism.Cherenkov

/-!
# EL-44 · Frank–Tamm flux from the radiation-zone track field

Use the transverse outgoing far electric amplitude of a straight
current track, with scalar outgoing Green normalization 1/(4π).
The magnetic amplitude follows the plane-wave Maxwell relation with
admittance κ/(μω). With the angular-frequency Fourier convention the
positive-frequency spectral flux is the real complex Poynting product
divided by π. The azimuthal integral and normalization by the path length
2vT cancel the κvT factor of the angular delta and give exactly
q² μ ω/(4π) times the transverse factor. The Green far-field model and
the Poynting spectral convention are inputs; endpoints and near
fields of an actual conserved current are outside this model.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory Filter Matrix
open scoped Topology Matrix

/-- Transverse sine of the polar angle, extended by zero off the angular interval. -/
noncomputable def cherenkovPolarSine (u : ℝ) : ℝ :=
  Real.sqrt (max 0 (1 - u ^ 2))

/-- Radius-scaled outgoing electric amplitude with the track axis along e₃. -/
noncomputable def cherenkovRadiationE (q μ ω κ v T u : ℝ) : Fin 3 → ℂ :=
  let s := cherenkovPolarSine u
  let A := ((μ * ω / (4 * Real.pi) * q * v * s : ℝ) : ℂ) * Complex.I *
    cherenkovTrackAmplitude T (ω - κ * v * u)
  A • ![-(u : ℂ), 0, (s : ℂ)]

/-- Radius-scaled outgoing magnetic amplitude from the transverse E field. -/
noncomputable def cherenkovRadiationH (q μ ω κ v T u : ℝ) : Fin 3 → ℂ :=
  let n : Fin 3 → ℂ := ![(cherenkovPolarSine u : ℂ), 0, (u : ℂ)]
  ((κ / (μ * ω) : ℝ) : ℂ) • (n ⨯₃ cherenkovRadiationE q μ ω κ v T u)

/-- Radius-scaled real radial spectral flux per unit solid angle. -/
noncomputable def cherenkovPoyntingSpectrum (q μ ω κ v T u : ℝ) : ℝ :=
  let n : Fin 3 → ℂ := ![(cherenkovPolarSine u : ℂ), 0, (u : ℂ)]
  (n ⬝ᵥ (cherenkovRadiationE q μ ω κ v T u ⨯₃
    fun i => star (cherenkovRadiationH q μ ω κ v T u i))).re / Real.pi

/-- Taking the real Poynting product derives the track-frequency coefficient
and transverse weight, including the azimuthal symmetry of the flux. -/
theorem cherenkov_poynting_spectrum_eq (q μ ω κ v T u : ℝ)
    (hμ : μ ≠ 0) (hω : ω ≠ 0) :
    cherenkovPoyntingSpectrum q μ ω κ v T u =
      μ * κ * ω / (16 * Real.pi ^ 3) * (q * v) ^ 2 * (2 * T) ^ 2 *
      max 0 (1 - u ^ 2) * Real.sinc ((ω - κ * v * u) * T) ^ 2 := by
  sorry

/-- Positive-frequency flux integrated over direction, per unit path length. -/
noncomputable def cherenkovTrackSpectrumPerLength (q μ ω κ v T : ℝ) : ℝ :=
  (2 * Real.pi / (2 * v * T)) * ∫ u : ℝ, cherenkovPoyntingSpectrum q μ ω κ v T u

/-- The long-track limit of the Maxwell radiation-zone Poynting spectrum. -/
theorem frankTamm_of_radiation_zone_track (q μ ω v c n : ℝ)
    (hμ : 0 < μ) (hω : 0 < ω) (hv : 0 < v) (hc : 0 < c) (hn : 0 < n) :
    Tendsto (fun T => cherenkovTrackSpectrumPerLength q μ ω (n * ω / c) v T)
      atTop (𝓝 (if c < v * n then frankTamm q μ ω v c n else 0)) := by
  sorry

end Coelestis.Electromagnetism
