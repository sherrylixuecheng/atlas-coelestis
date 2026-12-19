import Coelestis.Electromagnetism.CherenkovFiniteTrack
import Coelestis.Electromagnetism.CherenkovLongTrack
import Coelestis.Electromagnetism.Cherenkov

/-!
# EL-45 · Frank–Tamm flux from the radiation-zone track field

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
  let s := cherenkovPolarSine u
  let B := μ * ω / (4 * Real.pi) * q * v * s *
    (2 * T * Real.sinc ((ω - κ * v * u) * T))
  have hs₂ : s ^ 2 = max 0 (1 - u ^ 2) :=
    Real.sq_sqrt (le_max_left _ _)
  have hgeom : (u ^ 2 + s ^ 2) ^ 2 * s ^ 2 = max 0 (1 - u ^ 2) := by
    rw [hs₂]
    by_cases h : 0 ≤ 1 - u ^ 2
    · rw [max_eq_right h]
      ring
    · simp [max_eq_left (le_of_not_ge h)]
  have hAmp : ((μ * ω / (4 * Real.pi) * q * v * s : ℝ) : ℂ) * Complex.I *
      cherenkovTrackAmplitude T (ω - κ * v * u) = (B : ℂ) * Complex.I := by
    rw [cherenkov_track_amplitude]
    dsimp [B]
    push_cast
    ring
  have hFlux :
      cherenkovPoyntingSpectrum q μ ω κ v T u =
        (κ / (μ * ω)) * (u ^ 2 + s ^ 2) ^ 2 * B ^ 2 / Real.pi := by
    have hE : cherenkovRadiationE q μ ω κ v T u =
        ((B : ℂ) * Complex.I) • ![-(u : ℂ), 0, (s : ℂ)] := by
      unfold cherenkovRadiationE
      change ((((μ * ω / (4 * Real.pi) * q * v * s : ℝ) : ℂ) * Complex.I *
        cherenkovTrackAmplitude T (ω - κ * v * u)) • ![-(u : ℂ), 0, (s : ℂ)]) = _
      rw [hAmp]
    let a := κ / (μ * ω)
    unfold cherenkovPoyntingSpectrum cherenkovRadiationH
    change (![↑s, 0, ↑u] ⬝ᵥ (cherenkovRadiationE q μ ω κ v T u ⨯₃
      fun i => star (((a : ℂ) • (![↑s, 0, ↑u] ⨯₃ cherenkovRadiationE q μ ω κ v T u)) i))).re /
      Real.pi = a * (u ^ 2 + s ^ 2) ^ 2 * B ^ 2 / Real.pi
    rw [hE]
    simp [cross_apply, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, Complex.star_def] <;> ring
  rw [hFlux, show B ^ 2 =
    (μ * ω / (4 * Real.pi) * q * v * (2 * T * Real.sinc ((ω - κ * v * u) * T))) ^ 2 *
      s ^ 2 by dsimp [B]; ring]
  rw [show κ / (μ * ω) * (u ^ 2 + s ^ 2) ^ 2 *
      ((μ * ω / (4 * Real.pi) * q * v * (2 * T * Real.sinc ((ω - κ * v * u) * T))) ^ 2 *
        s ^ 2) =
      κ / (μ * ω) * ((u ^ 2 + s ^ 2) ^ 2 * s ^ 2) *
        (μ * ω / (4 * Real.pi) * q * v * (2 * T * Real.sinc ((ω - κ * v * u) * T))) ^ 2 by ring,
    hgeom]
  field_simp [hμ, hω, Real.pi_ne_zero] <;> ring

/-- Positive-frequency flux integrated over direction, per unit path length. -/
noncomputable def cherenkovTrackSpectrumPerLength (q μ ω κ v T : ℝ) : ℝ :=
  (2 * Real.pi / (2 * v * T)) * ∫ u : ℝ, cherenkovPoyntingSpectrum q μ ω κ v T u

/-- The long-track limit of the Maxwell radiation-zone Poynting spectrum. -/
theorem frankTamm_of_radiation_zone_track (q μ ω v c n : ℝ)
    (hμ : 0 < μ) (hω : 0 < ω) (hv : 0 < v) (hc : 0 < c) (hn : 0 < n) :
    Tendsto (fun T => cherenkovTrackSpectrumPerLength q μ ω (n * ω / c) v T)
      atTop (𝓝 (if c < v * n then frankTamm q μ ω v c n else 0)) := by
  let κ := n * ω / c
  let p := c / (v * n)
  let C := q ^ 2 * μ * ω / (4 * Real.pi)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hp : 0 < p := by dsimp [p]; positivity
  have hκp : κ * v * p = ω := by
    dsimp [κ, p]
    field_simp [hc.ne', hv.ne', hn.ne'] <;> ring
  have hdetune (T u : ℝ) : (ω - κ * v * u) * T = -((u - p) * (κ * v * T)) := by
    linear_combination -T * hκp
  have hscale : Tendsto (fun T : ℝ => κ * v * T) atTop atTop :=
    tendsto_id.const_mul_atTop (mul_pos hκ hv)
  have h := (cherenkov_transverse_limit p).comp hscale
  have h' := h.const_mul C
  have hLim : C * max 0 (1 - p ^ 2) =
      if c < v * n then frankTamm q μ ω v c n else 0 := by
    by_cases hcrit : c < v * n
    · have ht : p < 1 := (div_lt_one (mul_pos hv hn)).mpr hcrit
      rw [if_pos hcrit, max_eq_right (by nlinarith)]
      simp [C, p, frankTamm, div_pow, mul_pow]
    · have ht : 1 ≤ p := (one_le_div (mul_pos hv hn)).mpr (le_of_not_gt hcrit)
      rw [if_neg hcrit, max_eq_left (by nlinarith), mul_zero]
  rw [hLim] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  change C * (κ * v * T / Real.pi *
    ∫ u : ℝ, Real.sinc ((u - p) * (κ * v * T)) ^ 2 * max 0 (1 - u ^ 2)) =
      cherenkovTrackSpectrumPerLength q μ ω κ v T
  unfold cherenkovTrackSpectrumPerLength
  have hIntegrand (u : ℝ) : cherenkovPoyntingSpectrum q μ ω κ v T u =
      (μ * κ * ω / (16 * Real.pi ^ 3) * (q * v) ^ 2 * (2 * T) ^ 2) *
      (Real.sinc ((u - p) * (κ * v * T)) ^ 2 * max 0 (1 - u ^ 2)) := by
    rw [cherenkov_poynting_spectrum_eq _ _ _ _ _ _ _ hμ.ne' hω.ne',
      hdetune, Real.sinc_neg]
    ring
  simp_rw [hIntegrand]
  rw [integral_const_mul]
  dsimp [C]
  field_simp [hv.ne', hT.ne', Real.pi_ne_zero] <;> ring

end Coelestis.Electromagnetism
