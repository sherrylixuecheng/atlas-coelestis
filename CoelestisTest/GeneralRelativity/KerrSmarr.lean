import Coelestis.GeneralRelativity.KerrSmarr

/-!
# Tests for the Kerr Smarr formula and irreducible mass

* Schwarzschild (`M = 1`, `a = 0`): `r₊ = 2`, `A = 16π`, `S = 4π`, `T_H = 1/(8π)`, `Ω_H = 0`,
  so `2T_H S = 1 = M`.
* Extremal Kerr (`M = 1`, `a = 1`): `r₊ = r₋ = 1`, `T_H = 0`, `Ω_H = 1/2`, `J = 1`.
* `M = 1`, `a = 3/5`: `√(M² − a²) = 4/5`, `r₊ = 9/5`, `M_irr² = Mr₊/2 = 9/10`.
-/

namespace Coelestis.GeneralRelativity.Test

open Coelestis.GeneralRelativity

/-- Known answer: Schwarzschild horizon radius `r₊ = 2M`. -/
example : kerrRPlus 1 0 = 2 := by
  rw [kerrRPlus]; norm_num

/-- Known answer: Schwarzschild Hawking temperature `T_H = 1/(8πM)`. -/
example : kerrTemperature 1 0 = 1 / (8 * Real.pi) := by
  have hr : kerrRPlus 1 0 = 2 := by rw [kerrRPlus]; norm_num
  have hm : kerrRMinus 1 0 = 0 := by rw [kerrRMinus]; norm_num
  rw [kerrTemperature, kerrSurfaceGravity, hr, hm]
  field_simp; ring

/-- Known answer: extremal Kerr has zero temperature and `Ω_H = 1/(2M)`. -/
example : kerrTemperature 1 1 = 0 ∧ kerrAngularVelocity 1 1 = 1 / 2 := by
  have hr : kerrRPlus 1 1 = 1 := by rw [kerrRPlus]; norm_num
  have hm : kerrRMinus 1 1 = 1 := by rw [kerrRMinus]; norm_num
  refine ⟨?_, ?_⟩
  · rw [kerrTemperature, kerrSurfaceGravity, hr, hm]; norm_num
  · rw [kerrAngularVelocity, hr]; norm_num

/-- Known answer: `M = 1`, `a = 3/5` gives `M_irr² = 9/10`. -/
example : kerrIrreducibleMassSq 1 (3 / 5) = 9 / 10 := by
  have hs : Real.sqrt (1 ^ 2 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    rw [show (1 : ℝ) ^ 2 - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [kerrIrreducibleMassSq, kerrArea, kerrRPlus, hs]
  field_simp; ring

/-- Non-vacuity: the hypotheses of the Smarr and Christodoulou formulas hold for
`M = 1`, `a = 3/5`. -/
example :
    (1 : ℝ) = 2 * kerrTemperature 1 (3 / 5) * kerrEntropy 1 (3 / 5)
        + 2 * kerrAngularVelocity 1 (3 / 5) * kerrAngularMomentum 1 (3 / 5) ∧
      (1 : ℝ) ^ 2 = kerrIrreducibleMassSq 1 (3 / 5)
        + kerrAngularMomentum 1 (3 / 5) ^ 2 / (4 * kerrIrreducibleMassSq 1 (3 / 5)) :=
  ⟨kerr_smarr (by norm_num) (by norm_num), kerr_irreducible_mass (by norm_num) (by norm_num)⟩

end Coelestis.GeneralRelativity.Test
