import Coelestis.Electromagnetism.Cherenkov

/-!
# Tests for EL-21 · Cherenkov radiation: threshold, cone angle, Frank–Tamm expression

1. **The hypotheses can hold together**: `c = 1`, `n = 2`, `v = 1`, `ρ = 1` is off axis and above
   threshold, so `cherenkov_threshold` provides a stationary emission time; `c = 1`, `n = 1`, `v = 1/2`
   is below threshold and the arrival time is strictly increasing.
2. **Known answers**:
   - for `n v / c = 2` the cone angle is `cos θ = 1/2` at every stationary emission time;
   - for `c = 1`, `n = 2`, `v = 1` the first arrival at `(z, ρ) = (0, 1)` is `√3`;
   - `frankTamm 1 1 1 1 1 2 = (1/(4π)) · 3/4`;
   - in water (`n = 4/3`) the Frank–Tamm expression is not positive at `v = 0.7 c` (below
     the threshold `3c/4`) and is positive at `v = 0.8 c`.
-/

namespace Coelestis.Electromagnetism.Test

open Coelestis.Electromagnetism Real

/-- Test 1a: above threshold, a stationary emission time exists. -/
example : ∃ s, HasDerivAt (cherenkovArrival 1 2 1 0 1) 0 s :=
  (cherenkov_threshold (z := 0) one_pos two_pos one_pos one_ne_zero).mpr (by norm_num)

/-- Test 1b: below threshold the arrival time is strictly increasing. -/
example : StrictMono (cherenkovArrival 1 1 (1 / 2) 0 1) :=
  cherenkovArrival_strictMono one_pos one_pos (by norm_num) one_ne_zero (by norm_num)

/-- Test 2a: cone angle `cos θ = 1/2` for `n v / c = 2`. -/
example {s : ℝ} (hstat : HasDerivAt (cherenkovArrival 1 2 1 0 1) 0 s) :
    (0 - 1 * s) / √((0 - 1 * s) ^ 2 + 1 ^ 2) = 1 / 2 := by
  have := cherenkov_cone_angle one_pos two_pos one_pos one_ne_zero hstat
  simpa using this

/-- Test 2b: first arrival `√3` at `(0, 1)` for `c = 1`, `n = 2`, `v = 1`. -/
example : IsLeast (Set.range (cherenkovArrival 1 2 1 0 1)) (√3) := by
  have h := cherenkov_firstArrival (z := 0) one_pos two_pos one_pos one_ne_zero (by norm_num)
  norm_num at h
  exact h

/-- Test 2c: the trailing cone half-angle is `arcsin(1/2)` for `n v / c = 2`. -/
example : Real.sin (Real.arcsin (1 / 2 : ℝ)) = 1 / 2 := by
  have h := cherenkov_cone_halfAngle (c := 1) (n := 2) (v := 1) (z := 0) (ρ := 1) (t := √3)
    one_pos (by norm_num) one_pos one_ne_zero (by norm_num)
    (by norm_num : (1 : ℝ) * √3 - 0 = |(1 : ℝ)| * √((2 * 1 / 1) ^ 2 - 1))
  have e3 : ((1 : ℝ) * √3 - 0) ^ 2 + 1 ^ 2 = 2 ^ 2 := by
    rw [one_mul, sub_zero, Real.sq_sqrt (by norm_num)]; norm_num
  rw [e3, Real.sqrt_sq (by norm_num), abs_one] at h
  norm_num at h ⊢
  exact h

/-- Test 2d: known value of the Frank–Tamm algebraic factor. -/
example : frankTamm 1 1 1 1 1 2 = 1 / (4 * π) * (3 / 4) := by
  unfold frankTamm; norm_num

/-- Test 2e: above threshold, conversion from the SI spectral energy factor to photon yield. -/
example : frankTamm 1 1 2 1 1 2 / (1 * 2) = 3 / (16 * π) := by
  have h := frankTamm_photonNumber (e := 1) (μ₀ := 1) (ε₀ := 1) (ħ := 1) (ω := 2) (v := 1)
    (c := 1) (n := 2) one_pos one_pos (by norm_num) one_pos one_pos (by norm_num)
    (by norm_num) (by norm_num)
  rw [h]
  field_simp
  ring

/-- Test 2f: water, `v = 0.7 c`: the Frank–Tamm factor is below threshold. -/
example : ¬ 0 < frankTamm 1 1 1 (7 / 10) 1 (4 / 3) := by
  rw [frankTamm_pos_iff one_ne_zero one_pos one_pos (by norm_num) one_pos (by norm_num)]
  norm_num

/-- Test 2g: water, `v = 0.8 c`: above threshold. -/
example : 0 < frankTamm 1 1 1 (8 / 10) 1 (4 / 3) := by
  rw [frankTamm_pos_iff one_ne_zero one_pos one_pos (by norm_num) one_pos (by norm_num)]
  norm_num

end Coelestis.Electromagnetism.Test
