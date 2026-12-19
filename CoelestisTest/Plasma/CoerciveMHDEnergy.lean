import Coelestis.Plasma.CoerciveMHDEnergy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace Coelestis.Plasma

open scoped InnerProductSpace

-- Unit-frequency harmonic motion has a coercive stiffness and unit doubled energy.
example (t : ℝ) : ‖Real.cos t‖ ^ 2 ≤ 1 ∧ ‖-Real.sin t‖ ^ 2 ≤ 1 := by
  let A := ContinuousLinearMap.id ℝ ℝ
  have hcoerc (x : ℝ) : 1 * ‖x‖ ^ 2 ≤ ⟪x, A x⟫_ℝ := by
    simp [A]
  have hq (s : ℝ) : HasDerivAt Real.cos (-Real.sin s) s := Real.hasDerivAt_cos s
  have hv (s : ℝ) : HasDerivAt (fun s => -Real.sin s) (-A (Real.cos s)) s :=
    (Real.hasDerivAt_sin s).neg
  simpa [A, mhdPerturbationEnergy, real_inner_self_eq_norm_sq] using
    mhd_coercive_perturbation_bound A (by simp [A]) zero_lt_one hcoerc
      Real.cos (fun s => -Real.sin s) hq hv 0 t

end Coelestis.Plasma
