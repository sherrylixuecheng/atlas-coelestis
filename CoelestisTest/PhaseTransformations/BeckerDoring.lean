import Coelestis.PhaseTransformations.BeckerDoring

/-!
# Tests for PT-06 · Becker–Döring nucleation and the Zeldovich factor

1. **The hypotheses can hold together**: `σ = 1`, `Δμ = 2/3`, `kT = 1` satisfy `0 < σ`, `0 < Δμ`
   and `0 < kT`.
2. **Known answer**: for `σ = 1`, `Δμ = 2/3` the critical size is `1`, the barrier is `1/3`, and
   direct evaluation `ΔG(1) = −2/3 + 1 = 1/3` agrees; the theorems then give a zero derivative at
   `n = 1` and `ΔG″(1) = −2/9`.
3. **Known answer**: for `σ = Δμ = 1`, `ΔG(8) = −8 + 8^{2/3} = −4`.
4. **Known answer**: the Zeldovich factor for curvature `−2/9` and `kT = 1` is `√(1/(9π))`, and the
   Gaussian integral with `n₀ = 1` is its inverse.
5. **Known answer**: `J = Zβ*N e^{−ΔG*/kT}` with `Z = 2`, `β* = 3`, `N = 5`, `ΔG* = 0` is `30`.
-/

namespace Coelestis.PhaseTransformations.Test

open Real

/-- Test 1: the hypotheses hold together. -/
example : (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 / 3 ∧ (0 : ℝ) < 1 := by norm_num

/-- Test 2: the critical size for `σ = 1`, `Δμ = 2/3` is `1`. -/
private theorem clusterCriticalSize_one_twoThirds : clusterCriticalSize 1 (2 / 3) = 1 := by
  norm_num [clusterCriticalSize]

/-- Test 2: the barrier for `σ = 1`, `Δμ = 2/3` is `1/3`. -/
private theorem clusterBarrier_one_twoThirds : clusterBarrier 1 (2 / 3) = 1 / 3 := by
  norm_num [clusterBarrier]

/-- Test 2: direct evaluation of `ΔG(1)` agrees with the barrier. -/
example : clusterFreeEnergy 1 (2 / 3) 1 = 1 / 3 := by
  norm_num [clusterFreeEnergy]

/-- Test 2: the barrier theorem at the concrete values. -/
example : clusterFreeEnergy 1 (2 / 3) 1 = 1 / 3 := by
  have h := clusterFreeEnergy_criticalSize (σ := 1) (Δμ := 2 / 3) one_pos (by norm_num)
  rwa [clusterCriticalSize_one_twoThirds, clusterBarrier_one_twoThirds] at h

/-- Test 2: the derivative of `ΔG` vanishes at `n = 1`. -/
example : HasDerivAt (clusterFreeEnergy 1 (2 / 3)) 0 1 :=
  (hasDerivAt_clusterFreeEnergy_zero_iff one_pos (by norm_num) one_pos).mpr
    clusterCriticalSize_one_twoThirds.symm

/-- Test 2: `ΔG″(1) = −2/9` for `σ = 1`, `Δμ = 2/3`. -/
private theorem deriv_deriv_clusterFreeEnergy_one_twoThirds :
    deriv (deriv (clusterFreeEnergy 1 (2 / 3))) 1 = -(2 / 9) := by
  have h := hasDerivAt_deriv_clusterFreeEnergy_criticalSize (σ := 1) (Δμ := 2 / 3) one_pos
    (by norm_num)
  rw [clusterCriticalSize_one_twoThirds] at h
  rw [h.deriv]
  norm_num

/-- Test 3: `ΔG(8) = −4` for `σ = Δμ = 1`. -/
example : clusterFreeEnergy 1 1 8 = -4 := by
  have h8 : (8 : ℝ) ^ ((2 : ℝ) / 3) = 4 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast_mul (by norm_num)]
    norm_num
  rw [clusterFreeEnergy, h8]
  norm_num

/-- Test 4: the Zeldovich factor for curvature `−2/9` and `kT = 1` is `√(1/(9π))`. -/
example : zeldovichFactor (-(2 / 9)) 1 = √(1 / (9 * π)) := by
  rw [zeldovichFactor]
  congr 1
  field_simp

/-- Test 4: the Gaussian integral at the concrete values is the inverse Zeldovich factor. -/
example :
    ∫ n : ℝ, exp (deriv (deriv (clusterFreeEnergy 1 (2 / 3))) 1 * (n - 1) ^ 2 / (2 * 1)) =
      (zeldovichFactor (-(2 / 9)) 1)⁻¹ := by
  have h := integral_clusterFreeEnergy_gaussian_eq_inv_zeldovichFactor (σ := 1) (Δμ := 2 / 3)
    (kT := 1) one_pos (by norm_num) one_pos
  rw [clusterCriticalSize_one_twoThirds, deriv_deriv_clusterFreeEnergy_one_twoThirds] at h
  rw [deriv_deriv_clusterFreeEnergy_one_twoThirds]
  exact h

/-- Test 5: `J = 2 · 3 · 5 · e⁰ = 30`. -/
example : beckerDoringRate 2 3 5 0 1 = 30 := by
  norm_num [beckerDoringRate]

end Coelestis.PhaseTransformations.Test
