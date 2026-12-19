import Coelestis.Surface.WulffVariationRigidity

set_option autoImplicit false

open Coelestis.Surface

example : (fun _ : ℝ => (2 : ℝ)) 3 = (fun _ : ℝ => (2 : ℝ)) 0 + 0 * 3 :=
  wulff_variation_rigidity _ 0 (concaveOn_const 2 (convex_Ici 0))
    (hasDerivAt_const (0 : ℝ) (2 : ℝ)).hasDerivWithinAt
    (fun _ _ => by simp) 3 (by norm_num)
