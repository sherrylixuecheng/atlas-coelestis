import Coelestis.SpecialRelativity.ProperTimeSpeedBounds

set_option autoImplicit false

namespace Coelestis.SpecialRelativity

open Set Lightlike

-- A spatially stationary clock measures the coordinate time.
example : properTime (fun t : ℝ => fun _ : Fin 1 => t) 0 4 = 4 := by
  rw [proper_time_constant_speed (speedSq := 0) _ (by norm_num)]
  · norm_num
  · fun_prop
  · intro t _
    have h : HasDerivAt (fun t : ℝ => fun _ : Fin 1 => t) (fun _ => 1) t :=
      hasDerivAt_pi.mpr (fun _ => hasDerivAt_id t)
    rw [h.deriv]
  · intro t _
    simp [spatialSq]

/-! SR-18: moving clocks. -/

private lemma uniform_deriv (t : ℝ) :
    HasDerivAt (fun t : ℝ => ![t, 3 / 5 * t]) ![1, 3 / 5 * 1] t :=
  hasDerivAt_pi.2 fun i => by
    fin_cases i
    · exact hasDerivAt_id' t
    · exact (hasDerivAt_id' t).const_mul (3 / 5)

/-- Known answer: a clock moving uniformly at speed `3/5` for coordinate time `4` ages `16/5`. -/
example : properTime (fun t : ℝ => ![t, 3 / 5 * t]) 0 4 = 16 / 5 := by
  rw [proper_time_constant_speed (speedSq := 9 / 25) _ (by norm_num)]
  · rw [show (1 : ℝ) - 9 / 25 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  · exact contDiff_pi.2 fun i => by fin_cases i <;> simp <;> fun_prop
  · intro t _
    rw [(uniform_deriv t).deriv]
    simp
  · intro t _
    rw [(uniform_deriv t).deriv]
    norm_num [spatialSq]

private lemma accel_deriv (t : ℝ) :
    HasDerivAt (fun t : ℝ => ![t, t * t / 4]) ![1, (1 * t + t * 1) / 4] t :=
  hasDerivAt_pi.2 fun i => by
    fin_cases i
    · exact hasDerivAt_id' t
    · exact ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).div_const 4

/-- Two-sided bound with `sMin < sMax`: the accelerating clock `x = t²/4` on `[0, 1]` has
squared speed `t²/4 ∈ [0, 1/4]`, so its proper time lies in `[√(3/4), 1]`. -/
example : (1 - 0) * Real.sqrt (1 - 1 / 4) ≤ properTime (fun t : ℝ => ![t, t * t / 4]) 0 1 ∧
    properTime (fun t : ℝ => ![t, t * t / 4]) 0 1 ≤ (1 - 0) * Real.sqrt (1 - 0) := by
  refine proper_time_speed_bounds _ (by norm_num)
    (contDiff_pi.2 fun i => by fin_cases i <;> simp <;> fun_prop) ?_ ?_
  · intro t _
    rw [(accel_deriv t).deriv]
    simp
  · intro t ht
    rw [(accel_deriv t).deriv]
    obtain ⟨h0, h1⟩ := ht
    constructor
    · simp [spatialSq]
      positivity
    · simp [spatialSq]
      nlinarith

end Coelestis.SpecialRelativity
