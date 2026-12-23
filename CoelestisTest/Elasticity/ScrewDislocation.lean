import Coelestis.Elasticity.ScrewDislocation

/-!
# Tests for EA-05 · Volterra screw dislocation fields

Units with `μ = 1`, `b = 2π` (so `μ b / (2π) = 1`).

1. **The hypotheses can hold together**: `μ = 1 ≠ 0`, the point `(1, 0)` has `r² = 1 > 0` and lies
   off the cut, `x = −1 < 0` is on the cut, `0 < r₀ = 1 < R = e`.
2. **Known answer**: at `(1, 0)`, `σ_xz = 0`, `σ_yz = 1`; at `(0, 2)`, `σ_xz = −1/2`, `σ_yz = 0`
   (the stress is tangential and falls off as `1/r`).
3. **Known answer**: `u_z(1, 0) = 0`, `u_z(0, 1) = b/4 = π/2` (a quarter turn), and on the cut
   `u_z(−1, 0) = b/2 = π`.
4. **Known answer**: energy density at `r = 1` is `μ b² / (8π²) = 1/2`; the line energy between
   `r₀ = 1` and `R = e` is `μ b² / (4π) = π`.
-/

namespace Coelestis.Elasticity.ScrewTest

open Coelestis.Elasticity Real

private theorem hyp_witness :
    (1 : ℝ) ≠ 0 ∧ (0 : ℝ) < 1 ^ 2 + 0 ^ 2 ∧ ((0 : ℝ) < 1 ∨ (0 : ℝ) ≠ 0) ∧ (-1 : ℝ) < 0 ∧
      (0 : ℝ) < 1 ∧ 0 < exp 1 :=
  ⟨one_ne_zero, by norm_num, Or.inl one_pos, by norm_num, one_pos, exp_pos 1⟩

private theorem stressYZ_example : screwStressYZ 1 (2 * π) 1 0 = 1 := by
  unfold screwStressYZ; norm_num

private theorem stressXZ_example : screwStressXZ 1 (2 * π) 1 0 = 0 := by
  unfold screwStressXZ; simp

private theorem stressXZ_example' : screwStressXZ 1 (2 * π) 0 2 = -1 / 2 := by
  unfold screwStressXZ; field_simp; norm_num

private theorem magnitude_example :
    √(screwStressXZ 1 (2 * π) 0 2 ^ 2 + screwStressYZ 1 (2 * π) 0 2 ^ 2) = 1 / 2 := by
  rw [screwStress_magnitude_of_nonneg 1 (2 * π) 0 2 zero_le_one (by positivity) (by norm_num)]
  rw [show ((0 : ℝ) ^ 2 + 2 ^ 2) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  field_simp

private theorem displacement_example : screwDisplacement (2 * π) 1 0 = 0 := by
  unfold screwDisplacement; simp

private theorem displacement_quarter : screwDisplacement (2 * π) 0 1 = π / 2 := by
  unfold screwDisplacement
  simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_add, one_mul, Complex.arg_I]
  field_simp

private theorem displacement_cut_example : screwDisplacement (2 * π) (-1) 0 = π := by
  rw [screwDisplacement_cut _ _ (by norm_num)]; ring

private theorem energyDensity_example : screwEnergyDensity 1 (2 * π) 1 0 = 1 / 2 := by
  rw [screwEnergyDensity_eq 1 (2 * π) 1 0 one_ne_zero (by norm_num)]
  field_simp; ring

private theorem lineEnergy_example :
    ∫ r in (1 : ℝ)..exp 1, ∫ θ in (0 : ℝ)..2 * π,
      screwEnergyDensity 1 (2 * π) (r * cos θ) (r * sin θ) * r = π := by
  rw [screwLineEnergy_polar 1 (2 * π) 1 (exp 1) one_ne_zero one_pos (exp_pos 1), div_one,
    log_exp]
  field_simp; ring

private theorem circulation_example :
    ∫ t in (0 : ℝ)..2 * π,
        (screwGradX (2 * π) (1 * cos t) (1 * sin t) * (-(1 * sin t)) +
          screwGradY (2 * π) (1 * cos t) (1 * sin t) * (1 * cos t)) = 2 * π :=
  screwGrad_circulation (2 * π) 1 one_pos

end Coelestis.Elasticity.ScrewTest
