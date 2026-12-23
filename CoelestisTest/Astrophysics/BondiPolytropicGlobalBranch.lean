import Coelestis.Astrophysics.BondiPolytropicGlobalBranch

/-! AC-32 · The selected branch for γ = 4/3 meets Mach one at the sonic radius (part of AC-16). -/

set_option autoImplicit false

namespace CoelestisTest.Astrophysics

open Coelestis.Astrophysics

example : IsBondiPolytropicMach (4 / 3) 1 1 := by
  obtain ⟨m, hm, _⟩ :=
    bondi_polytropic_mach_unique (4 / 3) 1 (by norm_num) (by norm_num) (by norm_num)
  have h : m = 1 := hm.2.2.2.2 rfl
  simpa [h] using hm

example : ∃ m, IsBondiPolytropicMach (4 / 3) 2 m ∧ m < 1 := by
  obtain ⟨m, hm, _⟩ :=
    bondi_polytropic_mach_unique (4 / 3) 2 (by norm_num) (by norm_num) (by norm_num)
  exact ⟨m, hm, hm.2.2.2.1 (by norm_num)⟩

end CoelestisTest.Astrophysics
