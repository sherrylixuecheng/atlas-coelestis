import Coelestis.Astrophysics.BondiIsothermalGlobalBranch

/-! # Exact sonic root and a subsonic root at twice the sonic radius. -/
set_option autoImplicit false
namespace Coelestis.Astrophysics

example : IsBondiIsothermalMach 1 1 := by
  norm_num [IsBondiIsothermalMach, bondiMachPotential, bondiRadiusPotential]

example : ∃ w : ℝ, 0 < w ∧ w < 1 ∧ IsBondiIsothermalMach 2 w := by
  obtain ⟨w, hw, _⟩ := bondi_isothermal_mach_unique 2 (by norm_num)
  exact ⟨w, hw.1, hw.2.2.2.1 (by norm_num), hw⟩

end Coelestis.Astrophysics
