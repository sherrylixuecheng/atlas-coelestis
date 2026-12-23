import Coelestis.SolidElectronic.StarkLadderSpectrum

/-! BS-17 · One rung in the spectrum and a half-step in the resolvent. -/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

example : ¬ StarkLadderResolvent 0 1 (2 : ℂ) := by
  apply (stark_ladder_spectrum_iff 0 1 (by norm_num) 2).2
  exact ⟨2, by norm_num [starkEnergy]⟩

example : StarkLadderResolvent 0 1 (1 / 2 : ℂ) := by
  apply (stark_ladder_resolvent_iff 0 1 (by norm_num) (1 / 2)).2
  intro n h
  have hr := congrArg Complex.re h
  norm_num [starkEnergy] at hr
  have hn : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  linarith

-- Known answer with an offset and a negative rung: `E₀ = 1`, `Δ = 2`, `n = -2` gives `-3`.
example : ¬ StarkLadderResolvent 1 2 (-3 : ℂ) := by
  apply (stark_ladder_spectrum_iff 1 2 (by norm_num) (-3)).2
  exact ⟨-2, by norm_num [starkEnergy]⟩

end Coelestis.SolidElectronic
