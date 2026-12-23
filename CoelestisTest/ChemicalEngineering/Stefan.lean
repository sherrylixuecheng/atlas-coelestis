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

open Coelestis.ChemicalEngineering

-- Diffusivity α = 4, Stefan number 3, time 9: front 2λ√36 = 12λ and the interface balance.
example : ∃ lam : ℝ, 0 < lam ∧ stefanFront 4 lam 9 = 12 * lam ∧
    stefanTemperature 4 lam 9 0 = 1 ∧
    stefanTemperature 4 lam 9 (stefanFront 4 lam 9) = 0 ∧
    deriv (stefanFront 4 lam) 9 =
      -4 * 3 * deriv (stefanTemperature 4 lam 9) (stefanFront 4 lam 9) := by
  obtain ⟨lam, ⟨hlam, hroot⟩, _⟩ := stefan_parameter_existsUnique (St := 3) (by norm_num)
  obtain ⟨_, hwall, hinterface⟩ := (stefan_boundary (α := 4) (by norm_num) hlam).2 9 (by norm_num)
  refine ⟨lam, hlam, ?_, hwall, hinterface,
    (stefan_interface_balance_iff (α := 4) (St := 3) (t := 9) (by norm_num) hlam
      (by norm_num)).2 hroot⟩
  rw [stefanFront, show (4 : ℝ) * 9 = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  ring
