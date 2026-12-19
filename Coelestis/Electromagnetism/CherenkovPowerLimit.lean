import Coelestis.Electromagnetism.CherenkovGreenFarField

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
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [cross_apply, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
    Complex.mul_re, Complex.mul_im]
  ring

/-- Closed form of the finite-radius Green flux. -/
theorem cherenkov_green_poynting_eq (q μ ω κ v T u R : ℝ) :
    cherenkovGreenPoyntingSpectrum q μ ω κ v T u R =
      κ / (μ * ω) * (u ^ 2 + cherenkovPolarSine u ^ 2) ^ 2 *
        ‖((μ * ω * q * v * cherenkovPolarSine u : ℝ) : ℂ) * Complex.I *
          cherenkovScaledTrackGreen T ω κ v u R‖ ^ 2 / Real.pi := by
  have hE : cherenkovGreenTransverseE q μ ω κ v T u R =
      (((μ * ω * q * v * cherenkovPolarSine u : ℝ) : ℂ) * Complex.I *
        cherenkovScaledTrackGreen T ω κ v u R) •
        ![-(u : ℂ), 0, (cherenkovPolarSine u : ℂ)] := by
    funext i
    simp [cherenkovGreenTransverseE, Pi.smul_apply, smul_eq_mul]
  unfold cherenkovGreenPoyntingSpectrum cherenkovGreenTransverseH
  simp only []
  rw [hE, cherenkov_poynting_of_scalar]

/-- Closed form of the drafts' radiation-zone flux, in the same shape. -/
theorem cherenkov_poynting_spectrum_eq_norm (q μ ω κ v T u : ℝ) :
    cherenkovPoyntingSpectrum q μ ω κ v T u =
      κ / (μ * ω) * (u ^ 2 + cherenkovPolarSine u ^ 2) ^ 2 *
        ‖((μ * ω / (4 * Real.pi) * q * v * cherenkovPolarSine u : ℝ) : ℂ) * Complex.I *
          cherenkovTrackAmplitude T (ω - κ * v * u)‖ ^ 2 / Real.pi := by
  unfold cherenkovPoyntingSpectrum cherenkovRadiationH cherenkovRadiationE
  simp only []
  rw [cherenkov_poynting_of_scalar]

/-- The track Green integral is strongly measurable in the direction cosine. -/
theorem cherenkov_scaled_track_green_stronglyMeasurable (T ω κ v R : ℝ) :
    StronglyMeasurable (fun u => cherenkovScaledTrackGreen T ω κ v u R) := by
  unfold cherenkovScaledTrackGreen intervalIntegral
  have hf : StronglyMeasurable (fun p : ℝ × ℝ =>
      ((R / (4 * Real.pi * cherenkovTrackDistance R p.1 (v * p.2)) : ℝ) : ℂ) *
      Complex.exp (((ω * p.2 + κ * (cherenkovTrackDistance R p.1 (v * p.2) - R) : ℝ) : ℂ) *
        Complex.I)) := by
    apply Measurable.stronglyMeasurable
    unfold cherenkovTrackDistance
    fun_prop
  exact (hf.integral_prod_right' (ν := volume.restrict (Set.Ioc (-T) T))).sub
    (hf.integral_prod_right' (ν := volume.restrict (Set.Ioc T (-T))))

/-- Uniform bound on the scaled Green integral once R exceeds twice the track half-length. -/
theorem cherenkov_scaled_track_green_norm_le (T ω κ v u R : ℝ)
    (hT : 0 ≤ T) (hDir : |u| ≤ 1) (hFar : 2 * |v| * T < R) :
    ‖cherenkovScaledTrackGreen T ω κ v u R‖ ≤ T / Real.pi := by
  have hR0 : 0 < R := (by positivity : 0 ≤ 2 * |v| * T).trans_lt hFar
  have hu₂ : 0 ≤ 1 - u ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg u) hDir 2
    simpa [sq_abs] using sub_nonneg.mpr h
  have hp : 0 < 4 * Real.pi := by positivity
  have hpt : ∀ s ∈ Set.uIoc (-T) T,
      ‖((R / (4 * Real.pi * cherenkovTrackDistance R u (v * s)) : ℝ) : ℂ) *
        Complex.exp (((ω * s + κ * (cherenkovTrackDistance R u (v * s) - R) : ℝ) : ℂ) *
          Complex.I)‖ ≤ 2 / (4 * Real.pi) := by
    intro s hs
    have hsI : s ∈ Set.Icc (-T) T := by
      rw [Set.uIoc_of_le (by linarith : -T ≤ T)] at hs
      exact ⟨hs.1.le, hs.2⟩
    have hz : |v * s| ≤ |v| * T := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr hsI) (abs_nonneg _)
    have hproj : u * (v * s) ≤ |v| * T := by
      calc
        _ ≤ |u * (v * s)| := le_abs_self _
        _ ≤ 1 * (|v| * T) := by rw [abs_mul]; exact mul_le_mul hDir hz (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    let D := cherenkovTrackDistance R u (v * s)
    have hD : R / 2 ≤ D := by
      have hproj' : R / 2 ≤ R - u * (v * s) := by linarith
      have hd : R - u * (v * s) ≤ D := by
        unfold D cherenkovTrackDistance
        apply (Real.le_sqrt (by linarith : 0 ≤ R - u * (v * s))
          (add_nonneg (sq_nonneg _) (mul_nonneg hu₂ (sq_nonneg _)))).mpr
        linarith [mul_nonneg hu₂ (sq_nonneg (v * s))]
      exact hproj'.trans hd
    have hD0 : 0 < D := (by linarith : 0 < R / 2).trans_le hD
    change ‖((R / (4 * Real.pi * D) : ℝ) : ℂ) *
      Complex.exp (((ω * s + κ * (D - R) : ℝ) : ℂ) * Complex.I)‖ ≤ 2 / (4 * Real.pi)
    rw [norm_mul, Complex.norm_real, Complex.norm_exp]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, sub_zero, Real.exp_zero, mul_one, Real.norm_eq_abs]
    rw [abs_of_nonneg (div_nonneg hR0.le (mul_pos hp hD0).le)]
    rw [mul_comm (4 * Real.pi) D, ← div_div]
    apply (div_le_div_iff_of_pos_right hp).2
    exact (div_le_iff₀ hD0).mpr (by linarith)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  unfold cherenkovScaledTrackGreen
  refine h.trans (le_of_eq ?_)
  rw [abs_of_nonneg (by linarith : 0 ≤ T - -T)]
  field_simp
  ring

/-- The extended polar sine vanishes off the open angular interval. -/
theorem cherenkovPolarSine_eq_zero (u : ℝ) (hOutside : 1 ≤ |u|) : cherenkovPolarSine u = 0 := by
  have h := pow_le_pow_left₀ zero_le_one hOutside 2
  rw [one_pow, sq_abs] at h
  unfold cherenkovPolarSine
  rw [max_eq_left (by linarith), Real.sqrt_zero]

/-- The radiation-zone flux vanishes for |u| ≥ 1. -/
theorem cherenkov_poynting_spectrum_eq_zero (q μ ω κ v T u : ℝ) (hOutside : 1 ≤ |u|) :
    cherenkovPoyntingSpectrum q μ ω κ v T u = 0 := by
  rw [cherenkov_poynting_spectrum_eq_norm, cherenkovPolarSine_eq_zero u hOutside]
  simp

/-- The angular integral over ℝ equals the integral over [−1, 1]. -/
theorem cherenkov_poynting_integral_eq_interval (q μ ω κ v T : ℝ) :
    (∫ u : ℝ, cherenkovPoyntingSpectrum q μ ω κ v T u) =
      ∫ u in (-1 : ℝ)..1, cherenkovPoyntingSpectrum q μ ω κ v T u := by
  rw [intervalIntegral.integral_of_le (by norm_num),
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro u hu
  apply cherenkov_poynting_spectrum_eq_zero
  simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hu
  rcases hu with hu | hu
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

/-- Dominated convergence: the Green sphere power tends to the angular
integral of the radiation-zone Poynting spectrum. -/
theorem cherenkov_green_sphere_power_tendsto (q μ ω κ v T : ℝ) (hT : 0 ≤ T) :
    Tendsto (cherenkovGreenSpherePower q μ ω κ v T) atTop
      (𝓝 (2 * Real.pi * ∫ u : ℝ, cherenkovPoyntingSpectrum q μ ω κ v T u)) := by
  rw [cherenkov_poynting_integral_eq_interval]
  unfold cherenkovGreenSpherePower
  refine Tendsto.const_mul _ ?_
  let s := cherenkovPolarSine
  let bound : ℝ → ℝ := fun u => |κ / (μ * ω)| * (u ^ 2 + s u ^ 2) ^ 2 *
    (|μ * ω * q * v * s u| * (T / Real.pi)) ^ 2 / Real.pi
  have hs : Continuous s := by
    unfold s cherenkovPolarSine
    fun_prop
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ ?_ ?_
  · filter_upwards with R
    apply Measurable.aestronglyMeasurable
    simp_rw [cherenkov_green_poynting_eq]
    have hG := (cherenkov_scaled_track_green_stronglyMeasurable T ω κ v R).measurable
    have hc : Measurable (fun u : ℝ =>
        ((μ * ω * q * v * cherenkovPolarSine u : ℝ) : ℂ) * Complex.I) :=
      (Continuous.measurable (by unfold cherenkovPolarSine; fun_prop))
    have hpoly : Measurable (fun u : ℝ =>
        κ / (μ * ω) * (u ^ 2 + cherenkovPolarSine u ^ 2) ^ 2) :=
      (Continuous.measurable (by unfold cherenkovPolarSine; fun_prop))
    exact (hpoly.mul ((hc.mul hG).norm.pow_const 2)).div_const _
  · filter_upwards [eventually_gt_atTop (2 * |v| * T)] with R hR
    refine Eventually.of_forall fun u hu => ?_
    have hu' : |u| ≤ 1 := by
      rw [Set.uIoc_of_le (by norm_num)] at hu
      exact abs_le.mpr ⟨hu.1.le, hu.2⟩
    have hG := cherenkov_scaled_track_green_norm_le T ω κ v u R hT hu' hR
    rw [cherenkov_green_poynting_eq, Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (u ^ 2 + cherenkovPolarSine u ^ 2) ^ 2),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖((μ * ω * q * v * cherenkovPolarSine u : ℝ) : ℂ) *
        Complex.I * cherenkovScaledTrackGreen T ω κ v u R‖ ^ 2),
      abs_of_pos Real.pi_pos, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    unfold bound
    gcongr
  · exact (Continuous.intervalIntegrable (by unfold bound; fun_prop) _ _)
  · refine Eventually.of_forall fun u hu => ?_
    have hu' : |u| ≤ 1 := by
      rw [Set.uIoc_of_le (by norm_num)] at hu
      exact abs_le.mpr ⟨hu.1.le, hu.2⟩
    have h := cherenkov_scaled_track_green_tendsto T ω κ v u hT hu'
    simp_rw [cherenkov_green_poynting_eq, cherenkov_poynting_spectrum_eq_norm]
    have h' := ((((h.const_mul (((μ * ω * q * v * cherenkovPolarSine u : ℝ) : ℂ) *
      Complex.I)).norm).pow 2).const_mul (κ / (μ * ω) * (u ^ 2 + cherenkovPolarSine u ^ 2) ^ 2)).div_const
      Real.pi
    convert h' using 3
    rw [show ((μ * ω / (4 * Real.pi) * q * v * cherenkovPolarSine u : ℝ) : ℂ) * Complex.I *
        cherenkovTrackAmplitude T (ω - κ * v * u) =
        ((μ * ω * q * v * cherenkovPolarSine u : ℝ) : ℂ) * Complex.I *
        (((1 / (4 * Real.pi) : ℝ) : ℂ) * cherenkovTrackAmplitude T (ω - κ * v * u)) by
      push_cast; ring]

/-- Per unit path length 2vT, the Green sphere power tends to the drafts'
track spectrum per length. -/
theorem cherenkov_green_sphere_power_per_length_tendsto (q μ ω κ v T : ℝ) (hT : 0 ≤ T) :
    Tendsto (fun R => cherenkovGreenSpherePower q μ ω κ v T R / (2 * v * T)) atTop
      (𝓝 (cherenkovTrackSpectrumPerLength q μ ω κ v T)) := by
  have h := (cherenkov_green_sphere_power_tendsto q μ ω κ v T hT).div_const (2 * v * T)
  unfold cherenkovTrackSpectrumPerLength
  convert h using 2
  ring

/-- Headline: radius limit of the Green sphere power, then the long-track
limit, gives the Frank–Tamm spectrum above threshold and zero otherwise. -/
theorem frankTamm_of_green_sphere_power (q μ ω v c n : ℝ)
    (hμ : 0 < μ) (hω : 0 < ω) (hv : 0 < v) (hc : 0 < c) (hn : 0 < n) :
    (∀ T : ℝ, 0 ≤ T →
      Tendsto (fun R => cherenkovGreenSpherePower q μ ω (n * ω / c) v T R / (2 * v * T)) atTop
        (𝓝 (cherenkovTrackSpectrumPerLength q μ ω (n * ω / c) v T))) ∧
    Tendsto (fun T => cherenkovTrackSpectrumPerLength q μ ω (n * ω / c) v T) atTop
      (𝓝 (if c < v * n then frankTamm q μ ω v c n else 0)) :=
  ⟨fun T hT => cherenkov_green_sphere_power_per_length_tendsto q μ ω (n * ω / c) v T hT,
    frankTamm_of_radiation_zone_track q μ ω v c n hμ hω hv hc hn⟩

/-- Above threshold (c < v n) the iterated limit is the Frank–Tamm spectrum. -/
theorem frankTamm_of_green_sphere_power_above_threshold (q μ ω v c n : ℝ)
    (hμ : 0 < μ) (hω : 0 < ω) (hv : 0 < v) (hc : 0 < c) (hn : 0 < n)
    (hAbove : c < v * n) :
    Tendsto (fun T => limUnder atTop
        (fun R => cherenkovGreenSpherePower q μ ω (n * ω / c) v T R / (2 * v * T)))
      atTop (𝓝 (frankTamm q μ ω v c n)) := by
  have h := (frankTamm_of_green_sphere_power q μ ω v c n hμ hω hv hc hn).2
  simp only [hAbove, ↓reduceIte] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  exact ((frankTamm_of_green_sphere_power q μ ω v c n hμ hω hv hc hn).1 T hT).limUnder_eq.symm

end Coelestis.Electromagnetism
