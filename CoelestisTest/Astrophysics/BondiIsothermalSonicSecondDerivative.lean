import Coelestis.Astrophysics.BondiIsothermalSonicSecondDerivative

/-! AC-59 · Test the sonic curvature on a constructed selected Mach profile. -/

set_option autoImplicit false

open Coelestis.Astrophysics

example : ∃ m : ℝ → ℝ, (∀ x, 0 < x → IsBondiIsothermalMach x (m x)) ∧
    m 1 = 1 ∧ deriv m 1 = -1 ∧ deriv (deriv m) 1 = 5 / 3 := by
  have hExists (x : ℝ) : ∃ w, 0 < x → IsBondiIsothermalMach x w := by
    by_cases hx : 0 < x
    · obtain ⟨w, hw, _⟩ := bondi_isothermal_mach_unique x hx
      exact ⟨w, fun _ => hw⟩
    · exact ⟨1, fun h => (hx h).elim⟩
  choose m hm using hExists
  exact ⟨m, hm, (hm 1 zero_lt_one).2.2.2.2 rfl, (bondi_isothermal_sonic_derivative m hm).deriv,
    (bondi_isothermal_sonic_second_derivative m hm).deriv⟩

example : bondiMachPotential 1 = 1 / 2 ∧ bondiRadiusPotential 1 = 1 / 2 := by
  norm_num [bondiMachPotential, bondiRadiusPotential]

