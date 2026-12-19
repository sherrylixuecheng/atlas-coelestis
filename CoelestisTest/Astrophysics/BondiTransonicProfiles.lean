import Coelestis.Astrophysics.BondiTransonicProfiles

open Coelestis.Astrophysics

example : ∃ M : ℝ → ℝ, M 1 = 1 ∧ HasDerivAt M (-1) 1 := by
  obtain ⟨M, hM, hSlope⟩ := bondi_isothermal_transonic_profile
  exact ⟨M, (hM 1 zero_lt_one).2.2.2.2 rfl, hSlope⟩

example : ∃ M : ℝ → ℝ, M 1 = 1 ∧ HasDerivAt M (-Real.sqrt (1 / 2)) 1 := by
  obtain ⟨M, hM, hSlope⟩ := bondi_polytropic_transonic_profile (4 / 3) (by norm_num) (by norm_num)
  refine ⟨M, (hM 1 zero_lt_one).2.2.2.2 rfl, ?_⟩
  convert hSlope using 1 <;> norm_num
