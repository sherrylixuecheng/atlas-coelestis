import Coelestis.AdvancedQuantum.LandauTorusRefolding

/-! QA-19 · At unit flux the negative Fourier label samples the next cell. -/

open Coelestis.AdvancedQuantum

example (u : Fin 1 → ℝ → ℂ) :
    ((landauMatchedProfileEquiv 1 (by decide) 2).symm u).val (-1) 0 = u 0 2 := by
  change u _ (0 - ((-1 : ℤ) / 1) • (2 : ℝ)) = u 0 2
  norm_num
