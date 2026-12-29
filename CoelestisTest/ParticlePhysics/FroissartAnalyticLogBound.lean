import Coelestis.ParticlePhysics.FroissartAnalyticLogBound

/-! PP-21 checks with a nonzero constant analytic amplitude. -/

set_option autoImplicit false
open Metric Set
open Coelestis.AdvancedQuantum

namespace Coelestis.ParticlePhysics

private theorem constWave (l : ℕ) :
    froissartLegendreProjection (fun _ => (1 : ℝ)) l = if l = 0 then 1 else 0 := by
  have hP0 (x : ℝ) : legendreP 0 x = 1 := by
    rw [← legendrePoly_eval]
    simp [legendrePoly]
  by_cases hl : l = 0
  · subst l
    norm_num [froissartLegendreProjection, hP0, intervalIntegral.integral_const]
  · simp only [froissartLegendreProjection, if_neg hl, one_mul]
    have hEq : (fun x : ℝ => legendreP l x) = fun x => legendreP l x * legendreP 0 x := by
      simp [hP0]
    rw [hEq, integral_legendreP_mul_legendreP_of_lt (Nat.pos_of_ne_zero hl), zero_div]

-- The reduced weighted sum has its known nonzero value for a pure s-wave.
example :
    (∑' l : ℕ, (2 * (l : ℝ) + 1) * froissartLegendreProjection (fun _ => 1) l) / 4 = 1 / 4 := by
  rw [tsum_eq_single 0 (fun l hl => by simp [constWave, hl])]
  norm_num [constWave]

example :
    (∑' l : ℕ, (2 * (l : ℝ) + 1) * froissartLegendreProjection (fun _ => 1) l) / 4 ≤
      7 ^ 2 * Real.log 4 ^ 2 := by
  have hSqrt : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq_eq_abs]
    norm_num
  have hRadius : Real.exp (1 / Real.sqrt 4) ≤ Real.exp 1 := by
    rw [hSqrt, Real.exp_le_exp]
    norm_num
  have hAn : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ))
      (froissartJoukowski '' (closedBall (0 : ℂ) (Real.exp 1) \ ball 0 1)) :=
    fun _ _ => analyticAt_const
  have hCap : ∀ z ∈ sphere (0 : ℂ) (Real.exp 1), ‖(1 : ℂ)‖ ≤ (4 : ℝ) ^ (0 : ℕ) := by
    simp
  have hUnit (l : ℕ) : froissartLegendreProjection (fun _ => (1 : ℝ)) l ∈ Icc 0 1 := by
    by_cases hl : l = 0 <;> simp [constWave, hl]
  simpa using froissart_analytic_ellipse_log_sq (fun _ => (1 : ℂ)) (Real.exp 1) 4 0
    le_rfl hRadius hAn hCap (by simpa using hUnit)

end Coelestis.ParticlePhysics
