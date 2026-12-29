import Coelestis.ParticlePhysics.FroissartEllipseReconstruction
import Coelestis.ParticlePhysics.FroissartPartialWaves
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# PP-21 · Log-squared partial-wave bound from an analytic ellipse

At dimensionless squared energy `s ≥ 4`, take a complex amplitude whose real
boundary profile is the reduced absorptive profile. Assume analyticity near
the Joukowski image of the annulus and a boundary norm cap `s^N`, with outer
radius at least `exp(1/√s)`. Its Legendre projections then have an exponential
envelope with polynomial prefactor `s^(N+2)`. With a unit unitarity cap and
nonnegative partial waves, this gives the log-squared bound of PP-37 for the
weighted sum divided by `s`.

The physical scattering amplitude's analytic domain, the optical-theorem
normalization, the sharp prefactor and the Pomeranchuk theorem are separate
steps.
-/

set_option autoImplicit false
open Metric Set

namespace Coelestis.ParticlePhysics

/-- An energy-dependent Joukowski ellipse yields the exponential envelope of PP-37. -/
theorem froissart_analytic_ellipse_envelope (f : ℂ → ℂ) (R s : ℝ) (N : ℕ)
    (hs : 4 ≤ s) (hRadius : Real.exp (1 / Real.sqrt s) ≤ R)
    (hAn : AnalyticOnNhd ℂ f
      (froissartJoukowski '' (closedBall (0 : ℂ) R \ ball 0 1)))
    (hCap : ∀ z ∈ sphere (0 : ℂ) R, ‖f (froissartJoukowski z)‖ ≤ s ^ N)
    (hZero : froissartLegendreProjection (fun x => (f (x : ℂ)).re) 0 ≤ 1)
    (l : ℕ) :
    froissartLegendreProjection (fun x => (f (x : ℂ)).re) l ≤
      s ^ (N + 2) * Real.exp (-(l : ℝ) / Real.sqrt s) := by
  have hsPos : 0 < s := by linarith
  by_cases hlZero : l = 0
  · subst l
    simp only [Nat.cast_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
    exact hZero.trans (one_le_pow₀ (by linarith))
  have hl : 0 < l := Nat.pos_of_ne_zero hlZero
  let r := Real.sqrt s
  let q := Real.exp (-(1 / r))
  have hr : 0 < r := Real.sqrt_pos.mpr hsPos
  have hR : 1 < R := (Real.one_lt_exp_iff.mpr (one_div_pos.mpr hr)).trans_le hRadius
  have hRPos : 0 < R := by linarith
  have hq : R⁻¹ ≤ q := by
    dsimp [q]
    rw [Real.exp_neg]
    exact (inv_le_inv₀ hRPos (Real.exp_pos _)).mpr hRadius
  have hInvLt : R⁻¹ < 1 := hq.trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (one_div_pos.mpr hr)))
  have hGeo : (1 + r) * q ≤ r := by
    dsimp [q]
    rw [Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    calc
      1 + r = r * (1 / r + 1) := by field_simp [hr.ne'] <;> ring
      _ ≤ r * Real.exp (1 / r) := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hr.le
  have hGeomDen : (1 - R⁻¹)⁻¹ ≤ 1 + r := by
    rw [← one_div]
    apply (div_le_iff₀ (sub_pos.mpr hInvLt)).mpr
    have hRange : (1 + r) * R⁻¹ ≤ (1 + r) * q := mul_le_mul_of_nonneg_left hq (by positivity)
    nlinarith [hRange.trans hGeo]
  have hrLe : r ≤ s := (Real.sqrt_le_iff).mpr
    ⟨hsPos.le, by nlinarith [mul_nonneg hsPos.le (show 0 ≤ s - 1 by linarith)]⟩
  have hScale : 2 * (1 + r) ≤ s ^ 2 := by
    nlinarith [mul_nonneg hsPos.le (show 0 ≤ s - 4 by linarith)]
  have hPrefactor : (2 * s ^ N) / (1 - R⁻¹) ≤ s ^ (N + 2) := by
    rw [pow_add]
    calc
      _ = s ^ N * (2 * (1 - R⁻¹)⁻¹) := by rw [div_eq_mul_inv]; ring
      _ ≤ s ^ N * (2 * (1 + r)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGeomDen (by norm_num)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hScale (by positivity)
  have hTail : q ^ l = Real.exp (-(l : ℝ) / Real.sqrt s) := by
    rw [show q ^ l = Real.exp ((l : ℝ) * -(1 / r)) from (Real.exp_natCast_mul l _).symm]
    congr 1
    dsimp [r]
    ring
  let a := froissartLegendreProjection (fun x => (f (x : ℂ)).re) l
  calc
    a ≤ |a| := le_abs_self _
    _ ≤ (2 * s ^ N) * (R⁻¹) ^ l / (1 - R⁻¹) :=
      froissart_projection_of_analytic_ellipse f R (s ^ N) hR (by positivity) hAn hCap l hl
    _ = ((2 * s ^ N) / (1 - R⁻¹)) * (R⁻¹) ^ l := by simp only [div_eq_mul_inv]; ring
    _ ≤ s ^ (N + 2) * q ^ l :=
      mul_le_mul hPrefactor (pow_le_pow_left₀ (inv_nonneg.mpr hRPos.le) hq l)
        (pow_nonneg (inv_nonneg.mpr hRPos.le) l) (by positivity)
    _ = _ := by rw [hTail]

/-- Analyticity and the partial-wave unitarity cap imply reduced log-squared growth. -/
theorem froissart_analytic_ellipse_log_sq (f : ℂ → ℂ) (R s : ℝ) (N : ℕ)
    (hs : 4 ≤ s) (hRadius : Real.exp (1 / Real.sqrt s) ≤ R)
    (hAn : AnalyticOnNhd ℂ f
      (froissartJoukowski '' (closedBall (0 : ℂ) R \ ball 0 1)))
    (hCap : ∀ z ∈ sphere (0 : ℂ) R, ‖f (froissartJoukowski z)‖ ≤ s ^ N)
    (hUnit : ∀ l : ℕ, froissartLegendreProjection (fun x => (f (x : ℂ)).re) l ∈ Icc 0 1) :
    (∑' l : ℕ, (2 * (l : ℝ) + 1) * froissartLegendreProjection (fun x => (f (x : ℂ)).re) l) / s ≤
      ((N : ℝ) + 7) ^ 2 * Real.log s ^ 2 := by
  let a (l : ℕ) := froissartLegendreProjection (fun x => (f (x : ℂ)).re) l
  have hsExp : Real.exp 1 ≤ s := by linarith [Real.exp_one_lt_three]
  have h := partial_wave_log_sq a (N + 2) hsExp (fun l => (hUnit l).1) (fun l => (hUnit l).2)
    (froissart_analytic_ellipse_envelope f R s N hs hRadius hAn hCap (hUnit 0).2)
  convert h using 1 <;> push_cast <;> ring

end Coelestis.ParticlePhysics
