import Coelestis.ChemicalEngineering.Stefan

/-! # Tests for the one-phase Neumann solution -/

set_option autoImplicit false

namespace Coelestis.ChemicalEngineering.StefanTest

/-- A positive Stefan number admits a positive parameter and a front satisfying
all boundary and flux conditions together. -/
example : ∃ lam : ℝ, 0 < lam ∧ 0 < stefanFront 1 lam 1 ∧
    stefanTemperature 1 lam 1 0 = 1 ∧
    stefanTemperature 1 lam 1 (stefanFront 1 lam 1) = 0 ∧
    deriv (stefanFront 1 lam) 1 =
      -deriv (stefanTemperature 1 lam 1) (stefanFront 1 lam 1) := by
  obtain ⟨lam, ⟨hlam, hroot⟩, _⟩ := stefan_parameter_existsUnique (St := 1) one_pos
  obtain ⟨hfront, hwall, hinterface⟩ := (stefan_boundary (α := 1) one_pos hlam).2 1 one_pos
  refine ⟨lam, hlam, hfront, hwall, hinterface, ?_⟩
  simpa using (stefan_interface_balance_iff (α := 1) (St := 1) (t := 1)
    one_pos hlam one_pos).2 hroot

/-- Unit diffusivity and unit similarity parameter give a front at two at unit time. -/
example : stefanFront 1 1 1 = 2 := by
  norm_num [stefanFront]

end Coelestis.ChemicalEngineering.StefanTest
