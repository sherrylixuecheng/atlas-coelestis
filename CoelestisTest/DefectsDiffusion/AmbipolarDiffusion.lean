import Coelestis.DefectsDiffusion.AmbipolarDiffusion

/-!
# Tests for ambipolar diffusion of two charged species (DD-26, extension of DD-01)

1. **The hypotheses can hold together**: a 1:1 pair (`z₁ = 1`, `z₂ = −1`, `e = 1`) with
   `D₁ = B₁ = 1`, `D₂ = B₂ = 3` (Einstein relation with `k T = 1`), equal profiles
   `n₁ = n₂ = 1 + y` (neutral) and the potential `φ(y) = y/2` (field `E = −1/2`). At `x = 0`
   the fluxes are `J₁ = −1 + 1·1·1·(−1/2) = −3/2` and `J₂ = −3 + 3·1·(−1)·(−1/2) = −3/2`, so
   `z₁ J₁ + z₂ J₂ = 0`; the theorem then gives `J₁ = −D_a n₁'`.
2. **Known answer**: `D_a = (1·1·3 − 3·(−1)·1)/(1·1 − 3·(−1)) = 6/4 = 3/2`, which is also
   `2 D₁ D₂/(D₁ + D₂) = 6/4`, so the flux in test 1 is `−3/2`.
3. **Known answer, Einstein and plasma forms** agree with test 2, the equal-species value is `D`,
   and the denominator is positive for opposite charges.
-/

namespace Coelestis.DefectsDiffusion.Test

open Coelestis.DefectsDiffusion

private theorem deriv_n : deriv (fun y : ℝ => 1 + y) 0 = 1 :=
  ((hasDerivAt_id' (0 : ℝ)).const_add 1).deriv

private theorem deriv_φ : deriv (fun y : ℝ => y / 2) 0 = 1 / 2 :=
  ((hasDerivAt_id' (0 : ℝ)).div_const 2).deriv

/-- Test 1: neutrality and zero current hold together for the 1:1 pair. -/
private theorem zeroCurrent_example :
    1 * particleFlux 1 1 (1 * 1) (fun y => 1 + y) (fun y => y / 2) 0
      + (-1) * particleFlux 3 3 ((-1) * 1) (fun y => 1 + y) (fun y => y / 2) 0 = 0 := by
  simp only [particleFlux, deriv_n, deriv_φ]
  norm_num

/-- Test 1: the theorem applies to the witness. -/
example :
    particleFlux 1 1 (1 * 1) (fun y => 1 + y) (fun y => y / 2) 0 =
        -ambipolarDiffusivity 1 3 1 3 1 (-1) * deriv (fun y : ℝ => 1 + y) 0 ∧
      particleFlux 3 3 ((-1) * 1) (fun y => 1 + y) (fun y => y / 2) 0 =
        -ambipolarDiffusivity 1 3 1 3 1 (-1) * deriv (fun y : ℝ => 1 + y) 0 :=
  ambipolar_flux one_ne_zero (by norm_num) (by norm_num) (fun y => by ring) zeroCurrent_example

/-- Test 1: the self-consistent field of the witness is `E = −1/2`, `e n₁ E = (D₁ − D₂) n₁'/Den`. -/
example :
    1 * (fun y : ℝ => 1 + y) 0 * -(deriv (fun y : ℝ => y / 2) 0) =
      (1 - 3) * deriv (fun y : ℝ => 1 + y) 0 / (1 * 1 - 3 * (-1)) :=
  ambipolar_field one_ne_zero (by norm_num) (by norm_num) (fun y => by ring) zeroCurrent_example

/-- Test 2: known value of the ambipolar coefficient. -/
example : ambipolarDiffusivity 1 3 1 3 1 (-1) = 3 / 2 := by
  norm_num [ambipolarDiffusivity]

/-- Test 2: known value of the flux in the witness. -/
example : particleFlux 1 1 (1 * 1) (fun y => 1 + y) (fun y => y / 2) 0 = -3 / 2 := by
  simp only [particleFlux, deriv_n, deriv_φ]
  norm_num

/-- Test 3: Einstein form with `k = T = 1` gives `2 D₁ D₂/(D₁ + D₂) = 3/2`. -/
example : ambipolarDiffusivity 1 3 1 3 1 (-1) = 1 * 3 * (1 - (-1)) / (1 * 1 - (-1) * 3) :=
  ambipolarDiffusivity_einstein (k := 1) (T := 1) (by norm_num) (by norm_num) (by norm_num)

/-- Test 3: plasma form with `e = 1`, `μ_i = 1`, `μ_e = 3`, `D_i = 1`, `D_e = 3`. -/
example : ambipolarDiffusivity 1 3 (1 / 1) (3 / 1) 1 (-1) = (1 * 3 + 3 * 1) / (1 + 3) :=
  ambipolarDiffusivity_ion_electron one_ne_zero (by norm_num)

/-- Test 3: equal species. -/
example : ambipolarDiffusivity 5 5 2 2 1 (-1) = 5 :=
  ambipolarDiffusivity_same (by norm_num) (by norm_num)

/-- Test 3: opposite charges give a positive denominator. -/
example : 0 < (1 : ℝ) * 1 - 3 * (-1) :=
  ambipolar_den_pos one_pos (by norm_num) one_pos (by norm_num)

end Coelestis.DefectsDiffusion.Test
