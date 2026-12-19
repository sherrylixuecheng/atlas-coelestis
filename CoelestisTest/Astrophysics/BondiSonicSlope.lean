import Coelestis.Astrophysics.BondiSonicSlope

open Coelestis.Astrophysics

example : ∃ M : ℝ → ℝ, (∀ x, 0 < x → IsBondiIsothermalMach x (M x)) ∧
    HasDerivAt M (-1) 1 := by
  have hex (x : ℝ) : ∃ m, 0 < x → IsBondiIsothermalMach x m := by
    by_cases hx : 0 < x
    · obtain ⟨m,hm,_⟩ := bondi_isothermal_mach_unique x hx
      exact ⟨m,fun _ => hm⟩
    · exact ⟨1,fun h => (hx h).elim⟩
  choose M hM using hex
  exact ⟨M,hM,bondi_isothermal_sonic_derivative M hM⟩

example : IsBondiIsothermalMach 1 1 := by
  norm_num [IsBondiIsothermalMach, bondiMachPotential, bondiRadiusPotential]
