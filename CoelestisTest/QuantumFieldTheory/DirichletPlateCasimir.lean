import Coelestis.QuantumFieldTheory.DirichletPlateCasimir

open Coelestis.QuantumFieldTheory

set_option autoImplicit false

-- Unit separation witnesses the positive-separation hypothesis and gives the known energy.
example : 0 < (1 : ℝ) ∧ dirichletPlateEnergy 1 = -Real.pi ^ 2 / 1440 := by
  refine ⟨zero_lt_one, ?_⟩
  simpa using dirichlet_plate_energy 1 zero_lt_one

-- At twice unit separation the pressure is reduced by a factor of sixteen.
example : -deriv dirichletPlateEnergy 2 = -Real.pi ^ 2 / 7680 := by
  convert (dirichlet_plate_pressure 2 (by norm_num)).1 using 1
  norm_num
