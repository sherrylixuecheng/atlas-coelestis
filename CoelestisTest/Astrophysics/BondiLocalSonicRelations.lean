import Coelestis.Astrophysics.BondiLocalSonicRelations

open Coelestis.Astrophysics

example : ∃ M : ℝ → ℝ, (∀ x, 0 < x → IsBondiPolytropicMach (4/3) x (M x)) ∧
    HasDerivAt M (-Real.sqrt (1/2)) 1 := by
  have hex (x : ℝ) : ∃ m, 0 < x → IsBondiPolytropicMach (4/3) x m := by
    by_cases hx : 0 < x
    · obtain ⟨m,hm,_⟩ := bondi_polytropic_mach_unique (4/3) x (by norm_num) (by norm_num) hx
      exact ⟨m,fun _ => hm⟩
    · exact ⟨1,fun h => (hx h).elim⟩
  choose M hM using hex
  refine ⟨M,hM,?_⟩
  convert bondi_local_polytropic_sonic_slope (4/3) (by norm_num) (by norm_num) M hM using 1
  norm_num
