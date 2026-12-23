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

open Filter
open scoped Topology

namespace GLTest
open Coelestis.CondensedMatter

-- First-order (Bogomolny) data on [0, 3] at κ = 2: f = 0, A = x/√2.
example : (∫ x in (0 : ℝ)..3,
    glPlanarDensity 2 0 0 (x / Real.sqrt 2) (1 / Real.sqrt 2)) = 0 := by
  have h := glPlanar_matched_firstOrder_energy 2 0 3
    (fun _ => 0) (fun _ => 0) (fun x => x / Real.sqrt 2) (fun _ => 1 / Real.sqrt 2)
    (fun x => hasDerivAt_const x 0)
    (fun x => by simpa using (hasDerivAt_id x).div_const (Real.sqrt 2))
    continuous_const continuous_const (by simp) (fun _ _ => by simp)
  simpa using h

end GLTest
