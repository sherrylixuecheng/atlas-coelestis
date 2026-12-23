import Coelestis.Plasma.MHDNegativeEnergy
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Checks of growth from negative perturbation energy (PL-73)

Non-vacuity: on `H = ℝ` the stiffness `A = −1` is symmetric and the trajectory
`q = cosh`, `v = sinh` solves `q' = v`, `v' = −A q` and starts at rest, so both
theorems apply. Known answers: the potential energy `⟪q 0, A (q 0)⟫ = −1`, and at
`t = 1` the quadratic bound reads `2 ≤ cosh 1 ²`, with strict growth `1 < cosh 1 ²`.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open scoped InnerProductSpace

private noncomputable abbrev negStiff : ℝ →L[ℝ] ℝ := -(ContinuousLinearMap.id ℝ ℝ)

private noncomputable def coshTraj : ℝ → ℝ := fun s => (Real.exp s + Real.exp (-s)) / 2

private noncomputable def sinhTraj : ℝ → ℝ := fun s => (Real.exp s - Real.exp (-s)) / 2

private theorem negStiff_symm (x y : ℝ) : ⟪negStiff x, y⟫_ℝ = ⟪x, negStiff y⟫_ℝ := by
  simp [negStiff]

private theorem hasDerivAt_exp_neg (s : ℝ) :
    HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-s)) s := by
  simpa only [mul_neg, mul_one] using (hasDerivAt_neg' s).exp

private theorem coshTraj_deriv (s : ℝ) : HasDerivAt coshTraj (sinhTraj s) s := by
  have h := ((Real.hasDerivAt_exp s).add (hasDerivAt_exp_neg s)).div_const 2
  unfold coshTraj
  convert h using 1
  simp [sinhTraj, sub_eq_add_neg]

private theorem sinhTraj_deriv (s : ℝ) : HasDerivAt sinhTraj (-negStiff (coshTraj s)) s := by
  have h := ((Real.hasDerivAt_exp s).sub (hasDerivAt_exp_neg s)).div_const 2
  unfold sinhTraj
  convert h using 1
  simp [negStiff, coshTraj]

private theorem sinhTraj_zero : sinhTraj 0 = 0 := by simp [sinhTraj]

/-- Known answer: released at displacement `1`, the potential energy is `−1`. -/
example : coshTraj 0 = 1 ∧ ⟪coshTraj 0, negStiff (coshTraj 0)⟫_ℝ = -1 := by
  refine ⟨by norm_num [coshTraj], ?_⟩
  norm_num [coshTraj, negStiff, Real.inner_apply]

/-- The quadratic lower bound at `t = 1`: `1 + 1 ≤ cosh 1 ²`. -/
example : 2 ≤ ‖coshTraj 1‖ ^ 2 := by
  have h := mhd_displacement_sq_ge_of_release_from_rest negStiff negStiff_symm
    coshTraj sinhTraj coshTraj_deriv sinhTraj_deriv sinhTraj_zero (t := 1) zero_le_one
  have h0 : ‖coshTraj 0‖ ^ 2 - ⟪coshTraj 0, negStiff (coshTraj 0)⟫_ℝ * 1 ^ 2 = 2 := by
    norm_num [coshTraj, negStiff, Real.inner_apply]
  linarith

/-- Strict growth at `t = 1` from negative potential energy. -/
example : ‖coshTraj 0‖ ^ 2 < ‖coshTraj 1‖ ^ 2 :=
  mhd_displacement_sq_gt_of_negative_potential negStiff negStiff_symm
    coshTraj sinhTraj coshTraj_deriv sinhTraj_deriv sinhTraj_zero one_pos
    (by norm_num [coshTraj, negStiff, Real.inner_apply])

end Coelestis.Plasma
