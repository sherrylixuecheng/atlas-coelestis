import Coelestis.ChemicalEngineering.GraetzRadialGreenInverse

set_option autoImplicit false

open Coelestis.ChemicalEngineering

example : graetzRadialGreen (fun _ => 1) 1 = 0 ∧
    deriv (graetzRadialGreen (fun _ => 1)) 0 = 0 := by
  have h := graetz_radial_green_solves (fun _ => 1) continuous_const
  exact ⟨h.1, h.2.1⟩
