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

/-- PL-74: a moving curve with non-zero gradients. Along `ψ = Z` at `R = 1` the curve moves
with velocity `(1, 0)`, while `∂_Z F = 1`, `∂_Z p = 3` and the poloidal field is `B_R = -1`.
The toroidal current `Jφ = 5` balances `J_R Bφ − Jφ B_R = −2 + 5 = 3 = ∂_Z p`. -/
example (t : ℝ) : (fun _ : ℝ => (2 : ℝ)) t = 2 ∧ (fun _ : ℝ => (3 : ℝ)) t = 3 := by
  exact gradShafranov_constant_on_regular_curve
    (fun _ => 2) (fun _ => 3) (fun _ => 1) (fun _ => 0) (fun _ => 1)
    (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 3)
    (fun _ => 1) (fun _ => 0) (fun _ => 5)
    (by intro; norm_num) (by intro; exact Or.inr one_ne_zero)
    (by intro; norm_num) (by intro s; simpa using hasDerivAt_const s (2 : ℝ))
    (by intro s; simpa using hasDerivAt_const s (3 : ℝ))
    1 (by norm_num) (by intro; norm_num) t

end CoelestisTest.Plasma
