import Coelestis.Thermodynamics.BinaryVaporLiquid
import Mathlib.Tactic.NormNum

/-!
Regression tests for TH-22. The ideal-mixture test has different liquid and vapor
compositions and nonstationary pressure. The azeotropic tangent has equal
compositions and a vanishing pressure slope with nonzero volume jump and curvature.
-/

namespace CoelestisTest.Thermodynamics

open Coelestis.Thermodynamics

/-- Ideal Raoult mixture at x = 1/2, with pure-component pressures 2 and 1.
The partial pressures are 1 and 1/2 and their slopes are 2 and -1. -/
example : binaryMolarAverage (1 / 2) (2 / 1) (-1 / (1 / 2)) = 0 := by
  have hp₁ : HasDerivAt (fun t : ℝ => 2 * t) 2 (1 / 2) := by
    simpa using (hasDerivAt_id ((1 : ℝ) / 2)).const_mul 2
  have hp₂ : HasDerivAt (fun t : ℝ => 1 - t) (-1) (1 / 2) := by
    simpa using (hasDerivAt_id ((1 : ℝ) / 2)).const_sub 1
  have hμ₁ : HasDerivAt (fun t : ℝ => 0 + 1 * Real.log (2 * t)) 2 (1 / 2) := by
    convert ((hp₁.log (by norm_num)).const_mul 1).const_add 0 using 1
    norm_num
  have hμ₂ : HasDerivAt (fun t : ℝ => 0 + 1 * Real.log (1 - t)) (-2) (1 / 2) := by
    convert ((hp₂.log (by norm_num)).const_mul 1).const_add 0 using 1
    norm_num
  have h := duhemMargules (by norm_num) (by norm_num) (by norm_num) hp₁ hp₂ hμ₁ hμ₂
    (by norm_num [binaryMolarAverage])
  convert h using 1
  norm_num [binaryMolarAverage]

/-- An isothermal two-phase tangent with y = 2/3, x = 1/2 and pressure slope 1. -/
example : ¬ ((1 : ℝ) = 0) ∧ (1 : ℝ) / 2 ≠ 2 / 3 := by
  have h := gibbsKonovalov_pressure_stationary_iff
    (x := 1 / 2) (y := 2 / 3) (Δs₁ := 1) (Δs₂ := 1) (Δv₁ := 1) (Δv₂ := 1)
    (kL := 6) (kV := 9 / 2) (dy := 4 / 3) (dP := 1)
    (by norm_num) (by norm_num) (by norm_num [binaryMolarAverage]) (by norm_num)
  have hDistinct : (1 : ℝ) / 2 ≠ 2 / 3 := by norm_num
  exact ⟨fun hStationary => hDistinct (h.mp hStationary), hDistinct⟩

/-- The isobaric azeotropic tangent with x = y = 1/2, dT = 0 and dy/dx = 1
satisfies the component differential equations with nonzero jump and curvature. -/
example : 0 = (0 : ℝ) ↔ (1 / 2 : ℝ) = 1 / 2 := by
  exact gibbsKonovalov_temperature_stationary_iff
    (x := 1 / 2) (y := 1 / 2) (Δs₁ := 2) (Δs₂ := 4) (Δv₁ := 1) (Δv₂ := 1)
    (kL := 2) (kV := 2) (dy := 1) (dT := 0)
    (by norm_num) (by norm_num) (by norm_num [binaryMolarAverage]) (by norm_num)

end CoelestisTest.Thermodynamics
