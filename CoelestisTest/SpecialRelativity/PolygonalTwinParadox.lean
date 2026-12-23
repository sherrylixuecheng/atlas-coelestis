import Coelestis.SpecialRelativity.PolygonalTwinParadox

/-! Tests for the polygonal twin paradox (SR-03 extension). -/

set_option autoImplicit false

namespace Coelestis.SpecialRelativity.PolygonalTwinParadoxTest

open Coelestis.SpecialRelativity

/-- Known answer: a clock at rest for coordinate time `5` ages `τ = √(5² - 0²) = 5`. -/
example : minkowskiProperTime ((5 : ℝ), (0 : EuclideanSpace ℝ (Fin 1))) = 5 := by
  show Real.sqrt ((5 : ℝ) ^ 2 - ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2) = 5
  rw [norm_zero, show (5 : ℝ) ^ 2 - (0 : ℝ) ^ 2 = 5 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- A displacement at rest is future timelike. -/
private theorem rest_isFutureTimelike (t : ℝ) (ht : 0 < t) :
    IsFutureTimelikeVec (t, (0 : EuclideanSpace ℝ (Fin 3))) := by
  show ‖(0 : EuclideanSpace ℝ (Fin 3))‖ < t
  rw [norm_zero]
  exact ht

/-- Non-vacuity witness: a two-leg worldline in `1 + 3` dimensions whose legs are both future
timelike, so the hypotheses of `twin_paradox_polygonal` hold together. -/
example :
    ([((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))), ((2 : ℝ), (0 : EuclideanSpace ℝ (Fin 3)))].map
        minkowskiProperTime).sum ≤
      minkowskiProperTime
        [((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))), ((2 : ℝ), (0 : EuclideanSpace ℝ (Fin 3)))].sum := by
  apply twin_paradox_polygonal
  intro v hv
  rcases List.mem_cons.mp hv with h | h
  · rw [h]
    exact rest_isFutureTimelike 1 one_pos
  · rw [List.mem_singleton.mp h]
    exact rest_isFutureTimelike 2 two_pos

/-- A lightlike displacement `(‖x‖, x)` is future causal, so light-signal legs are admitted. -/
example (x : EuclideanSpace ℝ (Fin 1)) :
    IsFutureCausalVec (‖x‖, x) := by
  show ‖x‖ ≤ ‖x‖
  exact le_rfl

end Coelestis.SpecialRelativity.PolygonalTwinParadoxTest
