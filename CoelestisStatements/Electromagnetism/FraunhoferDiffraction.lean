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
  sorry

/-- Uniform Fourier-domain error incurred by dropping the aperture quadratic phase. -/
theorem fraunhofer_fourier_error_bound (aperture : AperturePlane → ℂ) (a R : ℝ)
    (hR : 0 ≤ R) (hIntegrable : Integrable aperture)
    (hSupport : ∀ᵐ r ∂volume, R < ‖r‖ → aperture r = 0) (ξ : AperturePlane) :
    ‖𝓕 (fun r ↦ diffractionPhase (a * ‖r‖ ^ 2) * aperture r) ξ - 𝓕 aperture ξ‖ ≤
      |a| * R ^ 2 * ∫ r, ‖aperture r‖ := by
  sorry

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
  sorry

end Coelestis.Electromagnetism
