import Coelestis.Plasma.GradShafranovFluxFunctions

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma

example (t : ℝ) : (fun _ : ℝ => (2 : ℝ)) t = 2 ∧ (fun _ : ℝ => (3 : ℝ)) t = 3 := by
  exact gradShafranov_constant_on_regular_curve
    (fun _ => 2) (fun _ => 3) (fun _ => 1) (fun _ => 1) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 1) (fun _ => 0)
    (by intro; norm_num) (by intro; exact Or.inl one_ne_zero)
    (by intro; norm_num) (by intro s; simpa using hasDerivAt_const s (2 : ℝ))
    (by intro s; simpa using hasDerivAt_const s (3 : ℝ))
    1 (by norm_num) (by intro; norm_num) t

end CoelestisTest.Plasma
