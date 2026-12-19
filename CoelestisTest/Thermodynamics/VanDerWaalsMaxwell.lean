import Coelestis.Thermodynamics.VanDerWaalsMaxwell

open Coelestis.Thermodynamics

-- Zero isotherm gives a nondegenerate interval with coincident tangents.
example :
    ∃ c : ℝ, ∀ v ∈ ({2, 3} : Set ℝ),
      maxwellVdwEnergy 0 1 0 v = c - 0 * v ∧ HasDerivAt (maxwellVdwEnergy 0 1 0) 0 v := by
  apply (vdw_equal_area_iff_common_tangent (a := 0) (RT := 0) (b := 1)
    (vl := 2) (vg := 3) (p := 0) (by norm_num) (by norm_num) (by norm_num)
    (by simp [maxwellVdwPressure]) (by simp [maxwellVdwPressure])).mp
  simp [maxwellVdwPressure]

example : maxwellVdwPressure 4 1 2 2 = 1 := by norm_num [maxwellVdwPressure]

-- Positive parameters with distinct, equal-pressure candidate volumes.
example : maxwellVdwPressure 32 1 9 2 = 1 ∧ maxwellVdwPressure 32 1 9 4 = 1 := by
  norm_num [maxwellVdwPressure]
