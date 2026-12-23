import Coelestis.DefectsDiffusion.WagnerParabolicOxidation

/-!
# Tests for Wagner parabolic oxidation (DD-14 extension)

1. **Known answer**: for `σ_eff ≡ 1` on `[μ₁, μ₂] = [0, 1]` the Wagner integral is `W = 1`, and
   with `Ω = 1` the parabolic rate constant is `k_p = 1`.
2. **The hypotheses can hold together, with growth**: `X(t) = √(1 + 2t)` is continuous on
   `[0, ∞)`, positive, and satisfies `dX/dt = Ω W / X = 1/√(1 + 2t)` for `t > 0`.
3. **Consequence**: for that history the theorem gives `X(4)² − X(0)² = 2 · 1 · 4 = 8`, which
   agrees with the direct value `(1 + 8) − 1 = 8`.
-/

namespace Coelestis.DefectsDiffusion.Test

open Coelestis.DefectsDiffusion Set

/-- Test 1: the Wagner integral of a unit coefficient over `[0, 1]`. -/
private theorem wagnerIntegral_one : wagnerIntegral (fun _ => (1 : ℝ)) 0 1 = 1 := by
  unfold wagnerIntegral
  rw [intervalIntegral.integral_const]
  norm_num

/-- Test 1 (continued): `k_p = Ω W = 1`. -/
example : parabolicRateConstant 1 (fun _ => (1 : ℝ)) 0 1 = 1 := by
  unfold parabolicRateConstant
  rw [wagnerIntegral_one, one_mul]

/-- The parabolic test history `X(t) = √(1 + 2t)`. -/
private noncomputable def testThickness (t : ℝ) : ℝ := Real.sqrt (1 + 2 * t)

private theorem testThickness_cont : ContinuousOn testThickness (Ici 0) := by
  show ContinuousOn (fun t : ℝ => Real.sqrt (1 + 2 * t)) (Ici 0)
  exact Continuous.continuousOn (by fun_prop)

private theorem testThickness_pos : ∀ t : ℝ, 0 < t → 0 < testThickness t := by
  intro t ht
  unfold testThickness
  exact Real.sqrt_pos.mpr (by linarith)

/-- Test 2: the test history obeys the Wagner growth law with `Ω = 1`, `σ_eff ≡ 1`,
`[μ₁, μ₂] = [0, 1]`. -/
private theorem testThickness_growth : ∀ t : ℝ, 0 < t →
    HasDerivAt testThickness
      (1 * wagnerFlux (wagnerIntegral (fun _ => (1 : ℝ)) 0 1) (testThickness t)) t := by
  intro t ht
  have hlin : HasDerivAt (fun y : ℝ => 1 + 2 * y) 2 t := by
    simpa using ((hasDerivAt_id' t).const_mul (2 : ℝ)).const_add (1 : ℝ)
  have hne : (1 : ℝ) + 2 * t ≠ 0 := (by linarith : (0 : ℝ) < 1 + 2 * t).ne'
  have hsq := hlin.sqrt hne
  show HasDerivAt (fun y => Real.sqrt (1 + 2 * y))
    (1 * wagnerFlux (wagnerIntegral (fun _ => (1 : ℝ)) 0 1) (Real.sqrt (1 + 2 * t))) t
  convert hsq using 1
  rw [wagnerIntegral_one, one_mul]
  unfold wagnerFlux
  rw [← div_div, div_self (two_ne_zero : (2 : ℝ) ≠ 0)]

/-- Test 3: the parabolic law for the test history at `t = 4`. -/
example : testThickness 4 ^ 2 - testThickness 0 ^ 2 = 8 := by
  have h := wagner_parabolic_law testThickness_cont testThickness_pos testThickness_growth
    (by norm_num : (0 : ℝ) ≤ 4)
  have hkp : parabolicRateConstant 1 (fun _ => (1 : ℝ)) 0 1 = 1 := by
    unfold parabolicRateConstant
    rw [wagnerIntegral_one, one_mul]
  rw [h, hkp]
  norm_num

/-- Test 3 (independent check): direct evaluation gives the same value. -/
example : testThickness 4 ^ 2 - testThickness 0 ^ 2 = 8 := by
  unfold testThickness
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  norm_num

end Coelestis.DefectsDiffusion.Test
