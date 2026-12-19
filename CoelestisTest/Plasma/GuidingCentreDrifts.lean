import Coelestis.Plasma.GuidingCentreDrifts

/-! # Guiding-centre drift sign and scale tests (PL-18) -/

open Matrix
open scoped Matrix

namespace Coelestis.Plasma

example : electricDrift ![(1 : ℝ), 0, 0] ![0, 0, 1] = ![0, -1, 0] := by
  ext i
  fin_cases i <;> norm_num [electricDrift, cross_apply, vec3_dotProduct]

example : gradBDrift 1 2 ![(0 : ℝ), 0, 1] ![1, 0, 0] = ![0, 2, 0] := by
  ext i
  fin_cases i <;> norm_num [gradBDrift, cross_apply, vec3_dotProduct]

example :
    (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi), -(4 : ℝ) * Real.cos θ ^ 2) = -2 := by
  convert slab_gradB_gyroaverage (m := 1) (vperp := 2) (g := 1) (B := 1)
    (by norm_num) using 1 <;> norm_num

example :
    (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
      1 * (-2 * Real.cos θ) * (1 * 2 * Real.cos θ)) = -2 := by
  convert slab_gradB_gyroaverage_of_circular_orbit (q := 1) (m := 1) (B := 1)
    (r := 2) (vperp := 2) (g := 1) (by norm_num) (by norm_num) using 1 <;> norm_num

end Coelestis.Plasma
