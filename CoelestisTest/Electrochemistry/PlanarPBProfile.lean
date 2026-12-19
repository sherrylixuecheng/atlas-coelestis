import Coelestis.Electrochemistry.PlanarPBProfile

/-! # Planar Poisson–Boltzmann checks
The nonlinear profile with `κ=1`, `g=1/2` has a nonzero surface field. -/
namespace CoelestisTest.Electrochemistry

open Coelestis.Electrochemistry Real

example : planarPBPotential 1 (1 / 2) 0 = 2 * log 3 := by
  have h := (planarPB_solution (κ := 1) (g := 1 / 2)
    (by norm_num) (by norm_num)).2.1
  norm_num at h ⊢
  exact h

example : HasDerivAt (planarPBPotential 1 (1 / 2)) (-8 / 3) 0 := by
  have h := ((planarPB_solution (κ := 1) (g := 1 / 2)
    (by norm_num) (by norm_num)).1 0 le_rfl).1
  norm_num [planarPBField] at h ⊢
  exact h

end CoelestisTest.Electrochemistry
