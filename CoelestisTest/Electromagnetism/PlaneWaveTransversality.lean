import Coelestis.Electromagnetism.PlaneWaveTransversality

/-!
Tests for `Coelestis.Electromagnetism.PlaneWaveTransversality` (catalogue id EL-06).
Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism.Test

open Coelestis.Electromagnetism

/-- Non-vacuity of the dispersion theorem: `k = e₃`, `e = e₁`, `b = e₂`, `ω = c = 1`. -/
example : (1 : ℝ) ^ 2 = 1 ^ 2 * (![0, 0, 1] ⬝ᵥ (![0, 0, 1] : Fin 3 → ℝ)) := by
  refine plane_wave_dispersion ![0, 0, 1] ![1, 0, 0] ![0, 1, 0] 1 1 one_ne_zero ?_ ?_ ?_ ?_
  · intro h
    have := congrFun h 0
    norm_num at this
  · norm_num [Matrix.vec3_dotProduct]
  · ext i
    fin_cases i <;> norm_num [cross_apply]
  · ext i
    fin_cases i <;> norm_num [cross_apply]

/-- A uniform field along the propagation direction is not transverse. -/
example : (∑ i, (![0, 0, 1] : Fin 3 → ℝ) i * (![0, 0, 1] : Fin 3 → ℝ) i) ≠ 0 := by
  refine (plane_wave_uniform_longitudinal_field ![0, 0, 1] ?_).2.2 0
  intro h
  have := congrFun h 2
  norm_num at this

end Coelestis.Electromagnetism.Test
