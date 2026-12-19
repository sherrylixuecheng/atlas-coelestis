import Coelestis.AdvancedQuantum.MixedProjectiveRepeatability

open Coelestis.AdvancedQuantum

open Matrix

example : trace ((1 : Matrix Unit Unit ℂ) *
    projectiveDensityPosterior 1 (1 : Matrix Unit Unit ℂ)) = 1 :=
  (mixed_projective_repeatability 1 1 (by simp) (by simp [Matrix.trace])).1
