import Coelestis.Plasma.MHDNegativeEnergy
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false

namespace Coelestis.Plasma

open scoped InnerProductSpace

/-- The scalar stiffness -1 admits release from rest at displacement 1. -/
example {t : ℝ} (ht : 0 ≤ t) :
    1 + t ^ 2 ≤ ‖(Real.exp t + Real.exp (-t)) / 2‖ ^ 2 := by
  let A := -(ContinuousLinearMap.id ℝ ℝ)
  let q := fun s : ℝ => (Real.exp s + Real.exp (-s)) / 2
  let v := fun s : ℝ => (Real.exp s - Real.exp (-s)) / 2
  have hExp (s : ℝ) : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-s)) s := by
    simpa only [mul_neg, mul_one] using (hasDerivAt_neg' s).exp
  have hq (s : ℝ) : HasDerivAt q (v s) s := by
    simpa [q, v, sub_eq_add_neg] using ((Real.hasDerivAt_exp s).add (hExp s)).div_const 2
  have hv (s : ℝ) : HasDerivAt v (-A (q s)) s := by
    simpa [A, q, v] using ((Real.hasDerivAt_exp s).sub (hExp s)).div_const 2
  have h := mhd_displacement_sq_ge_of_release_from_rest A
    (by intro x y; simp [A]) q v hq hv (by simp [v]) ht
  convert h using 1
  norm_num [q, A, Real.inner_apply]

end Coelestis.Plasma
