import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Scalar Fraunhofer diffraction from the paraxial Fresnel kernel (EL-43)

The aperture is a complex field on the Euclidean plane, extended by zero outside the aperture.
The scalar monochromatic model assumes the paraxial Fresnel kernel, with quadratic phase
coefficient `a = π / (λ z)` for positive wavelength `λ` and propagation distance `z`.
The common propagation prefactor `exp(2π i z / λ) / (i λ z)` is suppressed.

Expanding the squared distance gives the exit phase times the Fourier transform of the
quadratic-phase-modulated aperture. For an integrable aperture vanishing outside radius `R`
almost everywhere, omitting that modulation costs at most `|a| R²` times the L¹ norm, uniformly
in spatial frequency. The bound uses `|exp(i t) - 1| ≤ |t|`.

This treats the Fresnel-to-Fraunhofer step. The derivation of the Kirchhoff boundary integral
and the error in passing from it to the paraxial Fresnel kernel are outside the model.

See TU Delft Interactive Optics, chapter 6, equations (385) and (388).
-/

set_option autoImplicit false

open MeasureTheory
open scoped FourierTransform RealInnerProductSpace

namespace Coelestis.Electromagnetism

/-- The transverse aperture and observation plane. -/
abbrev AperturePlane := EuclideanSpace ℝ (Fin 2)

/-- The phase factor associated to a real optical phase. -/
noncomputable def diffractionPhase (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (t : ℂ))

/-- The Fresnel field with the propagation prefactor suppressed. -/
noncomputable def fresnelField
    (aperture : AperturePlane → ℂ) (a : ℝ) (x : AperturePlane) : ℂ :=
  ∫ r, diffractionPhase (a * ‖x - r‖ ^ 2) * aperture r

/-- The paraxial kernel factors into an exit phase and a Fourier transform of the modulated
aperture, at spatial frequency `a / π • x`. -/
theorem fresnelField_eq_fourier (aperture : AperturePlane → ℂ) (a : ℝ)
    (x : AperturePlane) :
    fresnelField aperture a x =
      diffractionPhase (a * ‖x‖ ^ 2) *
        𝓕 (fun r ↦ diffractionPhase (a * ‖r‖ ^ 2) * aperture r) ((a / Real.pi) • x) := by
  rw [fresnelField, Real.fourier_eq', ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with r
  have hphase :
      a * ‖x - r‖ ^ 2 =
        a * ‖x‖ ^ 2 + (-2 * Real.pi * ⟪r, (a / Real.pi) • x⟫) + a * ‖r‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm r x]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hphase]
  simp only [diffractionPhase, Complex.ofReal_add, mul_add, Complex.exp_add, smul_eq_mul]
  rw [mul_comm Complex.I (↑(-2 * Real.pi * ⟪r, (a / Real.pi) • x⟫) : ℂ)]
  ring

/-- Uniform Fourier-domain error incurred by dropping the aperture quadratic phase. -/
theorem fraunhofer_fourier_error_bound (aperture : AperturePlane → ℂ) (a R : ℝ)
    (hR : 0 ≤ R) (hIntegrable : Integrable aperture)
    (hSupport : ∀ᵐ r ∂volume, R < ‖r‖ → aperture r = 0) (ξ : AperturePlane) :
    ‖𝓕 (fun r ↦ diffractionPhase (a * ‖r‖ ^ 2) * aperture r) ξ - 𝓕 aperture ξ‖ ≤
      |a| * R ^ 2 * ∫ r, ‖aperture r‖ := by
  let phase := fun r : AperturePlane ↦ diffractionPhase (a * ‖r‖ ^ 2)
  let kernel := fun r : AperturePlane ↦ Complex.exp ((↑(-2 * Real.pi * ⟪r, ξ⟫) : ℂ) *
    Complex.I)
  have hPhase : ∀ r, ‖phase r‖ = 1 := fun r ↦ Complex.norm_exp_I_mul_ofReal _
  have hKernel : ∀ r, ‖kernel r‖ = 1 := fun r ↦ Complex.norm_exp_ofReal_mul_I _
  have hContPhase : Continuous phase := by
    unfold phase diffractionPhase
    fun_prop
  have hContKernel : Continuous kernel := by
    unfold kernel
    fun_prop
  have hModulated : Integrable (fun r ↦ phase r * aperture r) :=
    hIntegrable.bdd_mul hContPhase.aestronglyMeasurable
      (Filter.Eventually.of_forall fun r ↦ (hPhase r).le)
  have hFirst : Integrable (fun r ↦ kernel r * (phase r * aperture r)) :=
    hModulated.bdd_mul hContKernel.aestronglyMeasurable
      (Filter.Eventually.of_forall fun r ↦ (hKernel r).le)
  have hSecond : Integrable (fun r ↦ kernel r * aperture r) :=
    hIntegrable.bdd_mul hContKernel.aestronglyMeasurable
      (Filter.Eventually.of_forall fun r ↦ (hKernel r).le)
  simp only [Real.fourier_eq', smul_eq_mul]
  change ‖(∫ r, kernel r * (phase r * aperture r)) - ∫ r, kernel r * aperture r‖ ≤ _
  rw [← integral_sub hFirst hSecond, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hIntegrable.norm.const_mul _)
  filter_upwards [hSupport] with r hOutside
  by_cases hr : ‖r‖ ≤ R
  · rw [← mul_sub, ← sub_one_mul, norm_mul, hKernel, one_mul, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hChord := Real.norm_exp_I_mul_ofReal_sub_one_le (x := a * ‖r‖ ^ 2)
    change ‖phase r - 1‖ ≤ ‖a * ‖r‖ ^ 2‖ at hChord
    refine hChord.trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖r‖)]
    exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg r) hR).2 hr)
      (abs_nonneg _)
  · simp [hOutside (lt_of_not_ge hr)]

/-- For positive wavelength and distance, the Fraunhofer field approximates the scalar
Fresnel field with normalized error bounded by `π R² / (λ z)` times the aperture L¹ norm. -/
theorem fresnelField_fraunhofer_error_bound (aperture : AperturePlane → ℂ) (wavelength z R : ℝ)
    (hWavelength : 0 < wavelength) (hDistance : 0 < z) (hR : 0 ≤ R)
    (hIntegrable : Integrable aperture)
    (hSupport : ∀ᵐ r ∂volume, R < ‖r‖ → aperture r = 0) (x : AperturePlane) :
    let a := Real.pi / (wavelength * z)
    ‖fresnelField aperture a x -
        diffractionPhase (a * ‖x‖ ^ 2) * 𝓕 aperture ((a / Real.pi) • x)‖ ≤
      a * R ^ 2 * ∫ r, ‖aperture r‖ := by
  dsimp only
  rw [fresnelField_eq_fourier, ← mul_sub, norm_mul, diffractionPhase,
      Complex.norm_exp_I_mul_ofReal, one_mul]
  have ha : 0 ≤ Real.pi / (wavelength * z) := div_nonneg Real.pi_pos.le (mul_pos hWavelength hDistance).le
  simpa only [abs_of_nonneg ha] using
    fraunhofer_fourier_error_bound aperture (Real.pi / (wavelength * z)) R hR hIntegrable hSupport
      ((Real.pi / (wavelength * z) / Real.pi) • x)

end Coelestis.Electromagnetism
