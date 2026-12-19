import Coelestis.Elasticity.RiceRectangularContours

set_option autoImplicit false

namespace CoelestisTest.Elasticity

open Coelestis.Elasticity

example : riceRectangleFlux (fun _ => 1) (fun _ => 0) (0, 0) (2, 3) = 0 := by
  norm_num [riceRectangleFlux, intervalIntegral.integral_const]

example : riceRectangleFlux (fun _ => 1) (fun _ => 0) (0, 0) (3, 3) =
    riceRectangleFlux (fun _ => 1) (fun _ => 0) (1, 1) (2, 2) := by
  apply rice_nested_rectangle_flux _ _ (fun _ => 0) (fun _ => 0)
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact continuous_const
  · exact continuous_const
  · intro x _ _
    exact ⟨hasFDerivAt_const 1 x, hasFDerivAt_const 0 x, by simp⟩

end CoelestisTest.Elasticity
