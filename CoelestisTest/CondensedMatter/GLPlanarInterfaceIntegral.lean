import Coelestis.CondensedMatter.GLPlanarInterfaceIntegral

set_option autoImplicit false

namespace CoelestisTest.CondensedMatter

open Coelestis.CondensedMatter

example : glPlanarDensity 1 1 0 0 0 = 0 := by
  norm_num [glPlanarDensity]

example : (∫ x in (0 : ℝ)..1, glPlanarDensity 1 (1 : ℝ) 0 0 0) = 0 := by
  have h := glPlanar_matched_firstOrder_energy 1 0 1
    (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun x => hasDerivAt_const x 1) (fun x => hasDerivAt_const x 0)
    continuous_const continuous_const rfl (fun _ _ => by norm_num)
  simpa using h

end CoelestisTest.CondensedMatter
