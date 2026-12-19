import Coelestis.Electromagnetism.FrankTammRadiationFlux

/-!
# EL-45 · Outgoing Green far field of a finite straight track

At fixed track duration and observation direction, a source position
z on the track has distance d from the observer. The limits d/R → 1
and d−R → −u z give the normalized outgoing Green amplitude, including
1/(4π), after radius scaling and removal of the common outgoing phase.
Transverse projection of the axial current gives the electric amplitude
in the existing Frank–Tamm radiation-zone calculation. This concerns
the finite straight-current contribution with the outgoing scalar
Green kernel, and then the sequential long-track limit of its far-field
model. Endpoint charge conservation and the full inverse Fourier
Poynting normalization are separate.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open Filter MeasureTheory
open scoped Topology

/-- Distance to an axial source at z, with observer radius R and direction cosine u. -/
noncomputable def cherenkovTrackDistance (R u z : ℝ) : ℝ :=
  Real.sqrt ((R - u * z) ^ 2 + (1 - u ^ 2) * z ^ 2)

/-- Distance and residual phase in the radiation-zone limit. -/
theorem cherenkov_track_distance_tendsto (u z : ℝ) (hu : |u| ≤ 1) :
    Tendsto (fun R => cherenkovTrackDistance R u z / R) atTop (𝓝 1) ∧
    Tendsto (fun R => cherenkovTrackDistance R u z - R) atTop (𝓝 (-(u * z))) := by
  have hu₂ : 0 ≤ 1 - u ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg u) hu 2
    simpa [sq_abs] using sub_nonneg.mpr h
  have hnonneg (R : ℝ) : 0 ≤ (R - u * z) ^ 2 + (1 - u ^ 2) * z ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg hu₂ (sq_nonneg _))
  have hz : Tendsto (fun R : ℝ => z / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hNorm : Tendsto (fun R : ℝ => (1 - u * (z / R)) ^ 2 +
      (1 - u ^ 2) * (z / R) ^ 2) atTop (𝓝 1) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub (hz.const_mul u)).pow 2).add
      ((hz.pow 2).const_mul (1 - u ^ 2))
  have hn : Tendsto (fun R => cherenkovTrackDistance R u z / R) atTop (𝓝 1) := by
    have h := (Real.continuous_sqrt.tendsto 1).comp hNorm
    rw [Real.sqrt_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    change Real.sqrt ((1 - u * (z / R)) ^ 2 + (1 - u ^ 2) * (z / R) ^ 2) =
      cherenkovTrackDistance R u z / R
    rw [show (1 - u * (z / R)) ^ 2 + (1 - u ^ 2) * (z / R) ^ 2 =
      ((R - u * z) ^ 2 + (1 - u ^ 2) * z ^ 2) / R ^ 2 by field_simp [hR.ne'] <;> ring,
      Real.sqrt_div (hnonneg R), Real.sqrt_sq hR.le]
    rfl
  refine ⟨hn, ?_⟩
  have hnum : Tendsto (fun R : ℝ => -(2 * u * z) + z ^ 2 / R) atTop (𝓝 (-(2 * u * z))) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun R : ℝ => z ^ 2 / R) atTop (𝓝 0)).const_add (-(2 * u * z))
  have hdiff := hnum.div (hn.add_const 1) (by norm_num)
  rw [show -(2 * u * z) / (1 + 1) = -(u * z) by ring] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  let D := cherenkovTrackDistance R u z
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hD₂ : D ^ 2 = (R - u * z) ^ 2 + (1 - u ^ 2) * z ^ 2 :=
    Real.sq_sqrt (hnonneg R)
  have hden : 0 < D / R + 1 := by positivity
  change (-(2 * u * z) + z ^ 2 / R) / (D / R + 1) = D - R
  apply (div_eq_iff hden.ne').mpr
  field_simp [hR.ne']
  linear_combination -hD₂

/-- Scaled Green integral after factoring out the common outgoing phase. -/
noncomputable def cherenkovScaledTrackGreen (T ω κ v u R : ℝ) : ℂ :=
  ∫ s in -T..T,
    ((R / (4 * Real.pi * cherenkovTrackDistance R u (v * s)) : ℝ) : ℂ) *
      Complex.exp (((ω * s + κ * (cherenkovTrackDistance R u (v * s) - R) : ℝ) : ℂ) * Complex.I)

/-- The scalar Green integral produces the finite-track amplitude and
its precise far-field prefactor. -/
theorem cherenkov_scaled_track_green_tendsto (T ω κ v u : ℝ)
    (hT : 0 ≤ T) (hu : |u| ≤ 1) :
    Tendsto (cherenkovScaledTrackGreen T ω κ v u) atTop
      (𝓝 (((1 / (4 * Real.pi) : ℝ) : ℂ) * cherenkovTrackAmplitude T (ω - κ * v * u))) := by
  unfold cherenkovScaledTrackGreen cherenkovTrackAmplitude
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => 2 / (4 * Real.pi)) ?_ ?_ (intervalIntegrable_const) ?_
  · filter_upwards with R
    apply Measurable.aestronglyMeasurable
    unfold cherenkovTrackDistance
    fun_prop
  · filter_upwards [eventually_gt_atTop (2 * |v| * T)] with R hR
    refine Eventually.of_forall fun s hs => ?_
    have hR0 : 0 < R := (by positivity : 0 ≤ 2 * |v| * T).trans_lt hR
    have hsI : s ∈ Set.Icc (-T) T := by
      rw [Set.uIoc_of_le (by linarith : -T ≤ T)] at hs
      exact ⟨hs.1.le, hs.2⟩
    have hz : |v * s| ≤ |v| * T := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr hsI) (abs_nonneg _)
    have hproj : u * (v * s) ≤ |v| * T := by
      calc
        _ ≤ |u * (v * s)| := le_abs_self _
        _ ≤ 1 * (|v| * T) := by rw [abs_mul]; exact mul_le_mul hu hz (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    have hu₂ : 0 ≤ 1 - u ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg u) hu 2
      simpa [sq_abs] using sub_nonneg.mpr h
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
    have hp : 0 < 4 * Real.pi := by positivity
    change ‖((R / (4 * Real.pi * D) : ℝ) : ℂ) *
      Complex.exp (((ω * s + κ * (D - R) : ℝ) : ℂ) * Complex.I)‖ ≤ 2 / (4 * Real.pi)
    rw [norm_mul, Complex.norm_real, Complex.norm_exp]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, sub_zero, Real.exp_zero, mul_one, Real.norm_eq_abs]
    rw [abs_of_nonneg (div_nonneg hR0.le (mul_pos hp hD0).le)]
    rw [mul_comm (4 * Real.pi) D, ← div_div]
    apply (div_le_div_iff_of_pos_right hp).2
    exact (div_le_iff₀ hD0).mpr (by linarith)
  · refine Eventually.of_forall fun s _ => ?_
    obtain ⟨hRatio, hDiff⟩ := cherenkov_track_distance_tendsto u (v * s) hu
    have hScale : Tendsto (fun R => R / (4 * Real.pi * cherenkovTrackDistance R u (v * s)))
        atTop (𝓝 (1 / (4 * Real.pi))) := by
      have h := (hRatio.const_mul (4 * Real.pi)).inv₀ (by positivity)
      simp only [mul_one, ← one_div] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      simp only [mul_div_assoc', one_div_div]
    have hPhase : Tendsto (fun R => ω * s + κ * (cherenkovTrackDistance R u (v * s) - R))
        atTop (𝓝 ((ω - κ * v * u) * s)) := by
      have h := (hDiff.const_mul κ).const_add (ω * s)
      convert h using 1 <;> ring
    exact hScale.ofReal.mul
      (Complex.continuous_exp.continuousAt.tendsto.comp (hPhase.ofReal.mul_const Complex.I))

/-- The transverse current contribution before the observation radius tends to infinity. -/
noncomputable def cherenkovGreenTransverseE (q μ ω κ v T u R : ℝ) (i : Fin 3) : ℂ :=
  ((μ * ω * q * v * cherenkovPolarSine u : ℝ) : ℂ) * Complex.I *
    cherenkovScaledTrackGreen T ω κ v u R *
    (![ -(u : ℂ), 0, (cherenkovPolarSine u : ℂ)] : Fin 3 → ℂ) i

/-- The Green calculation yields the same electric amplitude used in the
long-track Poynting-flux derivation. -/
theorem cherenkov_green_transverse_field_tendsto (q μ ω κ v T u : ℝ)
    (hT : 0 ≤ T) (hu : |u| ≤ 1) :
    Tendsto (cherenkovGreenTransverseE q μ ω κ v T u) atTop
      (𝓝 (cherenkovRadiationE q μ ω κ v T u)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have h := cherenkov_scaled_track_green_tendsto T ω κ v u hT hu
  have h' := (h.const_mul (((μ * ω * q * v * cherenkovPolarSine u : ℝ) : ℂ) * Complex.I)).mul_const
    ((![ -(u : ℂ), 0, (cherenkovPolarSine u : ℂ)] : Fin 3 → ℂ) i)
  have he : ((((μ * ω * q * v * cherenkovPolarSine u : ℝ) : ℂ) * Complex.I) *
      (((1 / (4 * Real.pi) : ℝ) : ℂ) * cherenkovTrackAmplitude T (ω - κ * v * u))) =
      ((μ * ω / (4 * Real.pi) * q * v * cherenkovPolarSine u : ℝ) : ℂ) * Complex.I *
        cherenkovTrackAmplitude T (ω - κ * v * u) := by
    push_cast
    ring
  rw [he] at h'
  simpa only [cherenkovGreenTransverseE, cherenkovRadiationE, Pi.smul_apply, smul_eq_mul] using h'

end Coelestis.Electromagnetism
