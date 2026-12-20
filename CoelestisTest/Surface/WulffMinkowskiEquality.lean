import Coelestis.Surface.WulffMinkowskiEquality
set_option autoImplicit false
open Coelestis.Surface Set
example : ∀ t ≥ 0, (fun _ : ℝ => (2 : ℝ)) t = (fun _ : ℝ => (2 : ℝ)) 0 + 0 * t := by
  intro t ht
  exact wulff_parallel_profile_eq_affine _ 0 (concaveOn_const 2 (convex_Ici 0))
    (hasDerivAt_const (0 : ℝ) (2 : ℝ)).hasDerivWithinAt
    (fun _ _ => by simp) t ht
