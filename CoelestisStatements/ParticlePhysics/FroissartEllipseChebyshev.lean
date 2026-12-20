import Mathlib
import CoelestisStatements.ParticlePhysics.FroissartChebyshevProjection

/-!
# PP-23 · Exponential tail from the circle contour in an ellipse coordinate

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
  have hc : ‖∮ z in C(0, R), f z / z^(n + 1)‖ ≤
      2 * Real.pi * R * (M / R^(n + 1)) := by
    apply circleIntegral.norm_integral_le_of_norm_le_const hR.le
    intro z hz
    rw [norm_div, norm_pow, mem_sphere_zero_iff_norm.mp hz]
    exact div_le_div_of_nonneg_right (hf z hz) (by positivity)
  refine hc.trans_eq ?_
  rw [pow_succ]
  field_simp [hR.ne'] <;> ring

end Coelestis.ParticlePhysics

end

/-!
# PP-23 · Analytic ellipse bounds for the angular coefficients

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
  have hCircle (t : ℝ) : circleMap (0 : ℂ) 1 t = Complex.exp ((t : ℂ) * Complex.I) := by
    simp [circleMap]
  have hJ (t : ℝ) : froissartJoukowski (circleMap 0 1 t) = (Real.cos t : ℂ) := by
    rw [froissartJoukowski, hCircle, ← Complex.exp_neg, ← neg_mul, ← Complex.two_cos,
      ← Complex.ofReal_cos]
    ring
  have hInt : (∮ z in C(0, 1), f (froissartJoukowski z) / z ^ (n + 1)) =
      ∫ t in (0 : ℝ)..2 * Real.pi, Complex.I *
        (Complex.exp (-(n : ℂ) * (t : ℂ) * Complex.I) * f (Real.cos t : ℂ)) := by
    unfold circleIntegral
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [deriv_circleMap, smul_eq_mul, hJ, hCircle]
    have he : -(n : ℂ) * (t : ℂ) * Complex.I = -((n : ℂ) * ((t : ℂ) * Complex.I)) := by ring
    rw [he, Complex.exp_neg, Complex.exp_natCast_mul, pow_succ]
    field_simp [Complex.exp_ne_zero]
    <;> ring
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hInt, intervalIntegral.integral_const_mul, froissartAngularMode]
  field_simp [hπ, Complex.I_ne_zero] <;> ring

/-- A bound on the amplitude on the physical ellipse bounds its actual
normalized angular Fourier mode, via contour deformation. -/
theorem froissart_angular_mode_ellipse_bound
    (f : ℂ → ℂ) (R M : ℝ) (hR : 1 < R)
    (hAn : AnalyticOnNhd ℂ f
      (froissartJoukowski '' (closedBall (0 : ℂ) R \ ball 0 1)))
    (hCap : ∀ z ∈ sphere (0 : ℂ) R, ‖f (froissartJoukowski z)‖ ≤ M)
    (n : ℕ) :
    ‖froissartAngularMode f n‖ ≤ M / R ^ n := by
  let A : Set ℂ := closedBall 0 R \ ball 0 1
  let G : ℂ → ℂ := fun z => f (froissartJoukowski z) / z ^ (n + 1)
  have hG : AnalyticOnNhd ℂ G A := by
    intro z hz
    have hz0 : z ≠ 0 := by
      intro h
      subst z
      exact hz.2 (mem_ball_self (by norm_num))
    have hJ : AnalyticAt ℂ froissartJoukowski z :=
      (analyticAt_id.add (analyticAt_id.inv hz0)).div analyticAt_const (by norm_num)
    exact ((hAn _ ⟨z, hz, rfl⟩).comp hJ).div (analyticAt_id.pow _) (pow_ne_zero _ hz0)
  have hDeform : (∮ z in C(0, R), G z) = ∮ z in C(0, 1), G z := by
    apply Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
      (by norm_num) hR.le countable_empty hG.continuousOn
    intro z hz
    exact (hG z ⟨ball_subset_closedBall hz.1.1,
      fun hzBall => hz.1.2 (ball_subset_closedBall hzBall)⟩).differentiableAt
  have hOuter : ‖∮ z in C(0, R), G z‖ ≤ 2 * Real.pi * M / R ^ n :=
    froissart_laurent_contour (fun z => f (froissartJoukowski z)) R M
      (by linarith) hCap n
  have hNorm : ‖(2 : ℂ) * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
    norm_num [norm_mul, Complex.norm_of_nonneg Real.pi_pos.le]
  rw [← froissart_angular_mode_unit_contour, ← hDeform, norm_div, hNorm]
  refine (div_le_div_of_nonneg_right hOuter Real.two_pi_pos.le).trans_eq ?_
  have hR0 : R ≠ 0 := by linarith
  field_simp [Real.pi_ne_zero, pow_ne_zero n hR0]

/-- The same ellipse bounds the real Chebyshev coefficients, with a factor
of two for the two angular frequencies at every positive index. -/
theorem froissart_chebyshev_mode_ellipse_bound
    (f : ℂ → ℂ) (R M : ℝ) (hR : 1 < R) (hM : 0 ≤ M)
    (hAn : AnalyticOnNhd ℂ f
      (froissartJoukowski '' (closedBall (0 : ℂ) R \ ball 0 1)))
    (hCap : ∀ z ∈ sphere (0 : ℂ) R, ‖f (froissartJoukowski z)‖ ≤ M)
    (n : ℕ) :
    |froissartChebyshevMode f n| ≤ (2 * M) * (R⁻¹) ^ n := by
  have hBound := (Complex.abs_re_le_norm (froissartAngularMode f n)).trans
    (froissart_angular_mode_ellipse_bound f R M hR hAn hCap n)
  rw [froissartChebyshevMode, abs_mul]
  by_cases hn : n = 0
  · subst n
    norm_num at hBound ⊢
    linarith
  · rw [if_neg hn, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), inv_pow]
    exact (mul_le_mul_of_nonneg_left hBound (by norm_num)).trans_eq (by ring)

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
  have hR0 : 0 < R := by linarith
  have hInv : R⁻¹ < 1 := by
    rw [← one_div]
    exact (div_lt_iff₀ hR0).2 (by simpa using hR)
  exact froissart_projection_of_chebyshev_series F hF (froissartChebyshevMode f)
    (2 * M) R⁻¹ (mul_nonneg (by norm_num) hM) (inv_nonneg.mpr hR0.le) hInv
    (froissart_chebyshev_mode_ellipse_bound f R M hR hM hAn hCap) hSeries l hl

end Coelestis.ParticlePhysics

end
