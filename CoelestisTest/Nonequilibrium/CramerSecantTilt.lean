import Coelestis.Nonequilibrium.CramerSecantTilt

open Coelestis.Nonequilibrium Set

example : ∃ t : ℝ, |deriv (fun _ : ℝ => (0 : ℝ)) t - 0| < 1 ∧
    t * deriv (fun _ : ℝ => (0 : ℝ)) t - 0 < 1 := by
  refine cramer_secant_tilt (fun _ => 0) (by fun_prop) ?_ 0 1 2 1
    (by norm_num) one_pos (by norm_num) le_rfl ?_
  · simp
    exact continuous_const
  · intro t _
    norm_num

/-! Non-degenerate instance: the Gaussian cumulant generating function `Λ(t) = t²/2`
(so `Λ' t = t`), target slope `x = 1`, rate `r = 1`, window `R = 2`, tolerance `δ = 1`.
The Legendre test `t - t²/2 < 1` holds on all of `ℝ` (maximum `1/2` at `t = 1`). -/

private lemma gaussian_cgf_deriv (t : ℝ) : deriv (fun s : ℝ => s ^ 2 / 2) t = t := by
  have h := (hasDerivAt_pow 2 t).div_const 2
  rw [h.deriv]
  ring

example : ∃ t : ℝ, |deriv (fun s : ℝ => s ^ 2 / 2) t - 1| < 1 ∧
    t * deriv (fun s : ℝ => s ^ 2 / 2) t - t ^ 2 / 2 < 1 :=
  cramer_secant_tilt (fun s : ℝ => s ^ 2 / 2) (by fun_prop)
    (by rw [show deriv (fun s : ℝ => s ^ 2 / 2) = id from funext gaussian_cgf_deriv]
        exact continuous_id)
    1 1 2 1 (by norm_num) one_pos (by norm_num) (by norm_num)
    (fun t _ => by nlinarith [sq_nonneg (t - 1)])

-- Known answer: the exact tilt `t = 1` satisfies both conclusions for the Gaussian.
example : |deriv (fun s : ℝ => s ^ 2 / 2) 1 - 1| = 0 ∧
    1 * deriv (fun s : ℝ => s ^ 2 / 2) 1 - (1 : ℝ) ^ 2 / 2 = 1 / 2 := by
  rw [gaussian_cgf_deriv]
  norm_num
