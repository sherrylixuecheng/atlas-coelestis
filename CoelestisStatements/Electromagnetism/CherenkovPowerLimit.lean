import CoelestisStatements.Electromagnetism.CherenkovGreenFarField

/-!
# EL-45 · Cherenkov power through a large sphere (dominated convergence)

Theory: Frank–Tamm spectrum of Cherenkov radiation, in the radiation-zone model
of the EL-45 drafts (`FrankTammRadiationFlux`, `CherenkovGreenFarField`).

Setting: a point charge q moves along the e₃ axis at speed v for the time
interval [−T, T], in a homogeneous medium with permeability μ, at angular
frequency ω and wave number κ (κ = nω/c in the headline). The observer sits at
radius R in the direction with cosine u = cos θ, in the azimuthal half-plane
φ = 0. The finite-radius field is the drafts' Green field
`cherenkovGreenTransverseE`: the outgoing scalar Green kernel e^{iκd}/(4πd),
radius-scaled (multiplied by R, common phase e^{iκR} removed), integrated over
the track, and projected transversely to the far direction n = (sin θ, 0, cos θ).
Here the magnetic amplitude is taken from the same plane-wave relation as in the
drafts, H = (κ/(μω)) n × E, and the flux per unit solid angle is
Re(n · (E × H̄))/π, the drafts' positive-frequency convention.
`cherenkovGreenSpherePower R` integrates this flux over the sphere in the
drafts' spherical coordinates: dΩ = du dφ, the factor R² of the surface element
absorbed by the radius scaling, and the φ integral equal to 2π because the model
field is written in one azimuthal half-plane (azimuthal symmetry is part of the
model, not derived).

What this module proves:
* `cherenkov_green_sphere_power_tendsto`: for T ≥ 0 the sphere power tends, as
  R → ∞, to 2π ∫ u, `cherenkovPoyntingSpectrum`, the angular integral used in
  `cherenkovTrackSpectrumPerLength`. No sign or threshold hypothesis is needed.
* `cherenkov_green_sphere_power_per_length_tendsto`: divided by the path length
  2vT, the limit is `cherenkovTrackSpectrumPerLength`.
* `frankTamm_of_green_sphere_power` (headline): for μ, ω, v, c, n > 0, the
  radius limit exists for each T ≥ 0 and equals the track spectrum per length,
  and the subsequent long-track limit T → ∞ is the Frank–Tamm spectrum
  q²μω/(4π)(1 − c²/(v²n²)) when c < vn and zero otherwise.
* `frankTamm_of_green_sphere_power_above_threshold`: above threshold, the
  iterated limit lim_T lim_R (sphere power / 2vT) is `frankTamm q μ ω v c n`.

Proof sketch: E is a complex scalar A times the fixed vector (−u, 0, sin θ),
which is orthogonal to n, so the flux equals (κ/(μω))(u² + sin²θ)²‖A‖²/π for
both the finite-radius and the limiting field. The track Green integral is
strongly measurable in u (parametric integral of a jointly measurable kernel),
and for R > 2|v|T and |u| ≤ 1 its norm is at most T/π, because the source
distance is at least R/2. This gives a continuous dominating function on
[−1, 1]. Pointwise convergence on (−1, 1] is the draft far-field theorem
`cherenkov_scaled_track_green_tendsto`; `intervalIntegral`'s dominated
convergence theorem gives the limit. The limiting spectrum vanishes for
|u| ≥ 1, so the interval integral equals the integral over ℝ. The long-track
step is the draft theorem `frankTamm_of_radiation_zone_track`.

Not covered: that the Green field (or a field built from the full conserved
current with stationary endpoints) solves the frequency-domain Maxwell
equations away from the trajectory; the drafts' Green field already drops the
longitudinal (scalar-potential) part and uses the far-zone transverse
projection and plane-wave H at every finite R, so this module proves convergence
of the flux of that model, not of the exact near-zone Poynting flux. Also not
covered: the radiation condition, dispersion n(ω), losses, the joint limit
(R, T) → ∞ (only the iterated limit R first, then T), and the Fourier
normalization of the Poynting convention (an input of the drafts).
Catalogue id: EL-45.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory Filter Matrix
open scoped Topology Matrix

/-- Plane-wave magnetic amplitude of the finite-radius Green electric field. -/
noncomputable def cherenkovGreenTransverseH (q μ ω κ v T u R : ℝ) : Fin 3 → ℂ :=
  let n : Fin 3 → ℂ := ![(cherenkovPolarSine u : ℂ), 0, (u : ℂ)]
  ((κ / (μ * ω) : ℝ) : ℂ) • (n ⨯₃ cherenkovGreenTransverseE q μ ω κ v T u R)

/-- Radius-scaled radial spectral flux per unit solid angle of the Green field at radius R. -/
noncomputable def cherenkovGreenPoyntingSpectrum (q μ ω κ v T u R : ℝ) : ℝ :=
  let n : Fin 3 → ℂ := ![(cherenkovPolarSine u : ℂ), 0, (u : ℂ)]
  (n ⬝ᵥ (cherenkovGreenTransverseE q μ ω κ v T u R ⨯₃
    fun i => star (cherenkovGreenTransverseH q μ ω κ v T u R i))).re / Real.pi

/-- Spectral power of the Green field through the sphere of radius R. -/
noncomputable def cherenkovGreenSpherePower (q μ ω κ v T R : ℝ) : ℝ :=
  2 * Real.pi * ∫ u in (-1 : ℝ)..1, cherenkovGreenPoyntingSpectrum q μ ω κ v T u R

/-- Flux of a transverse field A·(−u, 0, s) along n = (s, 0, u) with plane-wave H. -/
theorem cherenkov_poynting_of_scalar (a u s : ℝ) (A : ℂ) :
    (![(s : ℂ), 0, (u : ℂ)] ⬝ᵥ ((A • ![-(u : ℂ), 0, (s : ℂ)]) ⨯₃
      fun i => star (((a : ℂ) • (![(s : ℂ), 0, (u : ℂ)] ⨯₃ (A • ![-(u : ℂ), 0, (s : ℂ)]))) i))).re
      = a * (u ^ 2 + s ^ 2) ^ 2 * ‖A‖ ^ 2 := by
  sorry

/-- Closed form of the finite-radius Green flux. -/
theorem cherenkov_green_poynting_eq (q μ ω κ v T u R : ℝ) :
    cherenkovGreenPoyntingSpectrum q μ ω κ v T u R =
      κ / (μ * ω) * (u ^ 2 + cherenkovPolarSine u ^ 2) ^ 2 *
        ‖((μ * ω * q * v * cherenkovPolarSine u : ℝ) : ℂ) * Complex.I *
          cherenkovScaledTrackGreen T ω κ v u R‖ ^ 2 / Real.pi := by
  sorry

/-- Closed form of the drafts' radiation-zone flux, in the same shape. -/
theorem cherenkov_poynting_spectrum_eq_norm (q μ ω κ v T u : ℝ) :
    cherenkovPoyntingSpectrum q μ ω κ v T u =
      κ / (μ * ω) * (u ^ 2 + cherenkovPolarSine u ^ 2) ^ 2 *
        ‖((μ * ω / (4 * Real.pi) * q * v * cherenkovPolarSine u : ℝ) : ℂ) * Complex.I *
          cherenkovTrackAmplitude T (ω - κ * v * u)‖ ^ 2 / Real.pi := by
  sorry

/-- The track Green integral is strongly measurable in the direction cosine. -/
theorem cherenkov_scaled_track_green_stronglyMeasurable (T ω κ v R : ℝ) :
    StronglyMeasurable (fun u => cherenkovScaledTrackGreen T ω κ v u R) := by
  sorry

/-- Uniform bound on the scaled Green integral once R exceeds twice the track half-length. -/
theorem cherenkov_scaled_track_green_norm_le (T ω κ v u R : ℝ)
    (hT : 0 ≤ T) (hDir : |u| ≤ 1) (hFar : 2 * |v| * T < R) :
    ‖cherenkovScaledTrackGreen T ω κ v u R‖ ≤ T / Real.pi := by
  sorry

/-- The extended polar sine vanishes off the open angular interval. -/
theorem cherenkovPolarSine_eq_zero (u : ℝ) (hOutside : 1 ≤ |u|) : cherenkovPolarSine u = 0 := by
  sorry

/-- The radiation-zone flux vanishes for |u| ≥ 1. -/
theorem cherenkov_poynting_spectrum_eq_zero (q μ ω κ v T u : ℝ) (hOutside : 1 ≤ |u|) :
    cherenkovPoyntingSpectrum q μ ω κ v T u = 0 := by
  sorry

/-- The angular integral over ℝ equals the integral over [−1, 1]. -/
theorem cherenkov_poynting_integral_eq_interval (q μ ω κ v T : ℝ) :
    (∫ u : ℝ, cherenkovPoyntingSpectrum q μ ω κ v T u) =
      ∫ u in (-1 : ℝ)..1, cherenkovPoyntingSpectrum q μ ω κ v T u := by
  sorry

/-- Dominated convergence: the Green sphere power tends to the angular
integral of the radiation-zone Poynting spectrum. -/
theorem cherenkov_green_sphere_power_tendsto (q μ ω κ v T : ℝ) (hT : 0 ≤ T) :
    Tendsto (cherenkovGreenSpherePower q μ ω κ v T) atTop
      (𝓝 (2 * Real.pi * ∫ u : ℝ, cherenkovPoyntingSpectrum q μ ω κ v T u)) := by
  sorry

/-- Per unit path length 2vT, the Green sphere power tends to the drafts'
track spectrum per length. -/
theorem cherenkov_green_sphere_power_per_length_tendsto (q μ ω κ v T : ℝ) (hT : 0 ≤ T) :
    Tendsto (fun R => cherenkovGreenSpherePower q μ ω κ v T R / (2 * v * T)) atTop
      (𝓝 (cherenkovTrackSpectrumPerLength q μ ω κ v T)) := by
  sorry

/-- Headline: radius limit of the Green sphere power, then the long-track
limit, gives the Frank–Tamm spectrum above threshold and zero otherwise. -/
theorem frankTamm_of_green_sphere_power (q μ ω v c n : ℝ)
    (hμ : 0 < μ) (hω : 0 < ω) (hv : 0 < v) (hc : 0 < c) (hn : 0 < n) :
    (∀ T : ℝ, 0 ≤ T →
      Tendsto (fun R => cherenkovGreenSpherePower q μ ω (n * ω / c) v T R / (2 * v * T)) atTop
        (𝓝 (cherenkovTrackSpectrumPerLength q μ ω (n * ω / c) v T))) ∧
    Tendsto (fun T => cherenkovTrackSpectrumPerLength q μ ω (n * ω / c) v T) atTop
      (𝓝 (if c < v * n then frankTamm q μ ω v c n else 0)) := by
  sorry

/-- Above threshold (c < v n) the iterated limit is the Frank–Tamm spectrum. -/
theorem frankTamm_of_green_sphere_power_above_threshold (q μ ω v c n : ℝ)
    (hμ : 0 < μ) (hω : 0 < ω) (hv : 0 < v) (hc : 0 < c) (hn : 0 < n)
    (hAbove : c < v * n) :
    Tendsto (fun T => limUnder atTop
        (fun R => cherenkovGreenSpherePower q μ ω (n * ω / c) v T R / (2 * v * T)))
      atTop (𝓝 (frankTamm q μ ω v c n)) := by
  sorry

end Coelestis.Electromagnetism
