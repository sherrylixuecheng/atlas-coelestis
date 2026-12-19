import Coelestis.Microstructure.SphericalMullinsSekerkaFlux

open Coelestis.Microstructure
open scoped Topology

-- Equal capillary and far concentrations give the constant exterior field.
example : ∀ r : ℝ, r ≥ 1 → (fun _ : ℝ => (2 : ℝ)) r = 2 + (2 * 1 / 1 - 2) * 1 / r := by
  apply mullinsSekerka_radial_solution (fun _ => 2) 1 1 2 (by norm_num)
  · exact differentiable_const _
  · intro r _
    simpa using (hasDerivAt_const r (0 : ℝ))
  · norm_num
  · exact tendsto_const_nhds

-- At unit radius with zero capillary coefficient and unit driving, the velocity coefficient is 1.
example : HasDerivAt (fun r : ℝ => 1 + (2 * 0 / 1 - 1) * 1 / r) 1 1 := by
  norm_num at ⊢; simpa using mullinsSekerka_radial_boundary_derivative 1 0 1 (by norm_num)
