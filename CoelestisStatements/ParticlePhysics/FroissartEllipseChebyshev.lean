import Mathlib
import CoelestisStatements.ParticlePhysics.FroissartChebyshevProjection

/-!
# PP-21 · Exponential tail from the circle contour in an ellipse coordinate

In the Joukowski coordinate, circular contours of radius R > 1 give
ellipses in the angular plane. The nth nonnegative Laurent coefficient
has an R⁻ⁿ envelope from the uniform contour norm bound. Identification
of the scattering partial waves with the projected angular kernels and
derivation of the contour assumptions from scattering theory remain open.
-/

section

set_option autoImplicit false

open Metric

namespace Coelestis.ParticlePhysics

/-- The unnormalized Cauchy contour has geometric decay in the Laurent index. -/
theorem froissart_laurent_contour (f : ℂ → ℂ) (R M : ℝ) (hR : 0 < R)
    (hf : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f z‖ ≤ M) (n : ℕ) :
    ‖∮ z in C(0, R), f z / z^(n + 1)‖ ≤ 2 * Real.pi * M / R^n := by
  sorry

end Coelestis.ParticlePhysics

end

/-!
# PP-21 · Analytic ellipse bounds for the angular coefficients

The Joukowski image of the closed annulus between radii 1 and R is the
filled ellipse with foci ±1. The unit circle projects to the real
interval. For an amplitude holomorphic near this image, deform the
Laurent coefficient integral from radius one to R. The unit-radius
integral is the normalized Fourier coefficient of the cosine profile.
For the real absorptive profile, its real part, doubled at positive
indices, is the Chebyshev coefficient. The outer contour cap gives
geometric decay and therefore the Legendre projection bound whenever
the cosine profile is reconstructed by its Chebyshev series. The series
reconstruction and field-theoretic analyticity assumptions remain inputs.
-/

section

set_option autoImplicit false
open Complex Metric Set
open Polynomial.Chebyshev

namespace Coelestis.ParticlePhysics

/-- Joukowski parametrization with real foci at ±1. -/
noncomputable def froissartJoukowski (z : ℂ) : ℂ := (z + z⁻¹) / 2

/-- The normalized, nonnegative frequency of the cosine profile. -/
noncomputable def froissartAngularMode (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  (∫ t in (0 : ℝ)..2 * Real.pi,
    Complex.exp (-(n : ℂ) * (t : ℂ) * Complex.I) * f (Real.cos t : ℂ)) /
    (2 * (Real.pi : ℂ))

/-- Chebyshev coefficient for the real part of the cosine profile. The
zeroth mode is counted once and each positive mode twice. -/
noncomputable def froissartChebyshevMode (f : ℂ → ℂ) (n : ℕ) : ℝ :=
  (if n = 0 then 1 else 2) * (froissartAngularMode f n).re

/-- On the unit circle, the Joukowski image is the cosine coordinate and
the normalized contour integral is exactly the angular Fourier mode. -/
theorem froissart_angular_mode_unit_contour (f : ℂ → ℂ) (n : ℕ) :
    (∮ z in C(0, 1), f (froissartJoukowski z) / z ^ (n + 1)) /
      (2 * (Real.pi : ℂ) * Complex.I) = froissartAngularMode f n := by
  sorry

/-- A bound on the amplitude on the physical ellipse bounds its actual
normalized angular Fourier mode, via contour deformation. -/
theorem froissart_angular_mode_ellipse_bound
    (f : ℂ → ℂ) (R M : ℝ) (hR : 1 < R)
    (hAn : AnalyticOnNhd ℂ f
      (froissartJoukowski '' (closedBall (0 : ℂ) R \ ball 0 1)))
    (hCap : ∀ z ∈ sphere (0 : ℂ) R, ‖f (froissartJoukowski z)‖ ≤ M)
    (n : ℕ) :
    ‖froissartAngularMode f n‖ ≤ M / R ^ n := by
  sorry

/-- The same ellipse bounds the real Chebyshev coefficients, with a factor
of two for the two angular frequencies at every positive index. -/
theorem froissart_chebyshev_mode_ellipse_bound
    (f : ℂ → ℂ) (R M : ℝ) (hR : 1 < R) (hM : 0 ≤ M)
    (hAn : AnalyticOnNhd ℂ f
      (froissartJoukowski '' (closedBall (0 : ℂ) R \ ball 0 1)))
    (hCap : ∀ z ∈ sphere (0 : ℂ) R, ‖f (froissartJoukowski z)‖ ≤ M)
    (n : ℕ) :
    |froissartChebyshevMode f n| ≤ (2 * M) * (R⁻¹) ^ n := by
  sorry

/-- Once the cosine profile is reconstructed from its angular coefficients,
its physical Legendre projection inherits the ellipse decay rate. -/
theorem froissart_projection_of_analytic_ellipse_series
    (f : ℂ → ℂ) (F : ℝ → ℝ) (hF : Continuous F)
    (R M : ℝ) (hR : 1 < R) (hM : 0 ≤ M)
    (hAn : AnalyticOnNhd ℂ f
      (froissartJoukowski '' (closedBall (0 : ℂ) R \ ball 0 1)))
    (hCap : ∀ z ∈ sphere (0 : ℂ) R, ‖f (froissartJoukowski z)‖ ≤ M)
    (hSeries : ∀ x ∈ Icc (-1 : ℝ) 1, F x =
      ∑' n : ℕ, froissartChebyshevMode f n * (T ℝ (n : ℤ)).eval x)
    (l : ℕ) (hl : 0 < l) :
    |froissartLegendreProjection F l| ≤ (2 * M) * (R⁻¹) ^ l / (1 - R⁻¹) := by
  sorry

end Coelestis.ParticlePhysics

end
