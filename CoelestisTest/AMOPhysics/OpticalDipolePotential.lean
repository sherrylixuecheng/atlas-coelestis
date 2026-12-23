import Coelestis.AMOPhysics.OpticalDipolePotential

/-!
# Tests for the AM-18 supplement · Optical dipole potential

1. **The hypotheses can hold together**: red detuning `Δ = −3` with the standing-wave profile
   `Ω(x) = 4 cos x`, whose intensity is maximal at `x = 0`, satisfies `redDetuned_trap`; blue
   detuning `Δ = 3` with the same profile and the node `x = π/2` satisfies `blueDetuned_trap`;
   the linear profile `Ω(y) = 4y` satisfies `redDetuned_force`.
2. **Known answers**: `lightShift (−3) 4 = (3 − 5)/2 = −1` (attractive), `lightShift (−3) 0 = 0`,
   `lightShift 3 4 = 1` (repulsive); the red-detuned force derivative at `y = 1` for
   `Ω(y) = 4y` is `−(4·4)/(2·5) = −8/5`.
-/

namespace Coelestis.AMOPhysics.DipoleTest

open Coelestis.AMOPhysics

private lemma sqrt_25 : √((-3 : ℝ) ^ 2 + 4 ^ 2) = 5 := by
  rw [show (-3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Known answer: red-detuned light shift `−1`. -/
private theorem red_value : lightShift (-3) 4 = -1 := by
  have h : generalizedRabi (-3) 4 = 5 := by rw [generalizedRabi, sqrt_25]
  simp only [lightShift, dressedMinus, h]; norm_num

/-- Known answer: no light, no shift. -/
private theorem red_dark : lightShift (-3) 0 = 0 := by
  have h : generalizedRabi (-3) 0 = 3 := by
    rw [generalizedRabi, show (-3 : ℝ) ^ 2 + 0 ^ 2 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [lightShift, dressedMinus, h]; norm_num

/-- Known answer: blue-detuned light shift `+1`. -/
private theorem blue_value : lightShift 3 4 = 1 := by
  have h : generalizedRabi 3 4 = 5 := by
    rw [generalizedRabi, show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [lightShift, dressedPlus, h]; norm_num

/-- The intensity maximum is deeper than the dark point, consistent with `red_value`, `red_dark`. -/
example : lightShift (-3) 4 < lightShift (-3) 0 :=
  lightShift_red_strictAnti (by norm_num) (by norm_num)

/-- Non-vacuity of `redDetuned_trap`: a red-detuned standing wave traps at its antinode. -/
example : ∀ x, lightShift (-3) (4 * Real.cos 0) ≤ lightShift (-3) (4 * Real.cos x) ∧
    ((4 * Real.cos x) ^ 2 < (4 * Real.cos 0) ^ 2 →
      lightShift (-3) (4 * Real.cos 0) < lightShift (-3) (4 * Real.cos x)) :=
  redDetuned_trap (by norm_num) (fun x => 4 * Real.cos x) (fun x => by
    have := Real.cos_sq_le_one x
    simp only [Real.cos_zero]; nlinarith)

/-- Non-vacuity of `blueDetuned_trap`: a blue-detuned standing wave traps at its node. -/
example : ∀ x, lightShift 3 (4 * Real.cos (Real.pi / 2)) ≤ lightShift 3 (4 * Real.cos x) ∧
    ((4 * Real.cos (Real.pi / 2)) ^ 2 < (4 * Real.cos x) ^ 2 →
      lightShift 3 (4 * Real.cos (Real.pi / 2)) < lightShift 3 (4 * Real.cos x)) :=
  blueDetuned_trap (by norm_num) (fun x => 4 * Real.cos x) (fun x => by
    simp only [Real.cos_pi_div_two, mul_zero]; nlinarith [sq_nonneg (4 * Real.cos x)])

/-- Known answer for the force: `Ω(y) = 4y`, `Δ = −3`, at `y = 1`: `U' = −8/5`. -/
example : HasDerivAt (fun y => lightShift (-3) (4 * y)) (-8 / 5) 1 := by
  have h := redDetuned_force (Δ := -3) (by norm_num) (Ω := fun y => 4 * y) (x := 1)
    (by simpa using (hasDerivAt_id (1 : ℝ)).const_mul 4)
  convert h using 1
  simp only [mul_one]; rw [sqrt_25]; norm_num

end Coelestis.AMOPhysics.DipoleTest
