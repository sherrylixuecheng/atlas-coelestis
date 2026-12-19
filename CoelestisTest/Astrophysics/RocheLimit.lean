import Coelestis.Astrophysics.RocheLimit

/-!
# Tests for AC-15 · Roche limit, rigid-sphere version

* Known answer: equal densities and `R_M = 1` give `d_R = 2^{1/3}`, whose cube is `2`.
* Known answer for the tidal terms: `G = M = 1`, `d = 2`, `r = 1` give exact tidal
  acceleration `1 − 1/4 = 3/4` and first-order value `2/8 = 1/4`.
* Non-vacuity: with `G = R_M = ρ_M = ρ_m = r = d = 1` every hypothesis of
  `roche_lifting_iff` holds and the test mass is lifted (`4π/3 < 8π/3`), so `1 < d_R`.
-/

namespace Coelestis.Astrophysics.Test

/-- Known answer: `ρ_M = ρ_m`, `R_M = 1` gives `d_R = 2^{1/3}`. -/
example (ρ : ℝ) (hρ : 0 < ρ) : rocheLimitRigid 1 ρ ρ = (2 : ℝ) ^ (1 / 3 : ℝ) := by
  rw [rocheLimitRigid, one_mul, mul_div_assoc, div_self hρ.ne', mul_one]

/-- Known answer: the cube of that limit is `2`. -/
example : rocheLimitRigid 1 1 1 ^ 3 = 2 := by
  rw [rocheLimitRigid_cube one_pos one_pos]
  norm_num

/-- Known answers for the exact and first-order tidal accelerations. -/
example : exactTidalAccel 1 1 2 1 = 3 / 4 ∧ firstOrderTidalAccel 1 1 2 1 = 1 / 4 := by
  constructor <;> norm_num [exactTidalAccel, firstOrderTidalAccel]

/-- The linearisation theorem at `G = M = d = 1` gives derivative `2`. -/
example : HasDerivAt (exactTidalAccel 1 1 1) 2 0 := by
  convert exactTidalAccel_hasDerivAt_zero (G := 1) (M := 1) (d := 1) one_ne_zero using 1
  norm_num

/-- Non-vacuity of the lifting criterion: all hypotheses hold with unit values, the test mass
is lifted, and hence `1` lies inside the Roche limit. -/
example :
    surfaceGravity 1 (sphereMass 1 1) 1 < firstOrderTidalAccel 1 (sphereMass 1 1) 1 1 ∧
      (1 : ℝ) < rocheLimitRigid 1 1 1 := by
  have hlift : surfaceGravity 1 (sphereMass 1 1) 1 <
      firstOrderTidalAccel 1 (sphereMass 1 1) 1 1 := by
    norm_num [surfaceGravity, firstOrderTidalAccel, sphereMass] <;> linarith [Real.pi_pos]
  exact ⟨hlift, (roche_lifting_iff one_pos one_pos one_pos one_pos one_pos one_pos).1 hlift⟩

/-- Cross-check by a different route: `1 < 2^{1/3}` directly. -/
example : (1 : ℝ) < rocheLimitRigid 1 1 1 := by
  rw [rocheLimitRigid, one_mul]
  exact Real.one_lt_rpow (by norm_num) (by norm_num)

/-- Non-vacuity of the comparison of exact and linear tidal terms (`0 < r < d`). -/
example : firstOrderTidalAccel 1 1 2 1 ≤ exactTidalAccel 1 1 2 1 :=
  firstOrderTidalAccel_le_exactTidalAccel zero_le_one zero_le_one one_pos (by norm_num)

/-- The balance theorem applies with unit values. -/
example : surfaceGravity 1 (sphereMass 1 1) 1 =
    firstOrderTidalAccel 1 (sphereMass 1 1) (rocheLimitRigid 1 1 1) 1 :=
  roche_balance_at_limit one_pos one_pos one_pos one_pos

end Coelestis.Astrophysics.Test
