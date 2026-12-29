import Coelestis.GeneralRelativity.SchwarzschildStrongDeflectionAssembly

/-! A strictly subcritical closest approach with an exact positive bending bound. -/

open Real

namespace Coelestis.GeneralRelativity

example :
    1 ≤ schwarzschildDeflection ((1 - exp (-2 * (π + log 2 + 1))) / 3) := by
  let z := -2 * (π + log 2 + 1)
  let δ := exp z
  let ε := (1 - δ) / 3
  have hδ : 0 < δ := exp_pos _
  have hCompare : z < -2 * log 2 := by dsimp [z]; linarith [Real.pi_pos]
  have hAlt : exp (-2 * log 2) = 1 / 4 := by
    rw [show -2 * log 2 = -(log 2 + log 2) by ring,
      exp_neg, exp_add, exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hSmall : δ ≤ 1 / 4 := by
    rw [← hAlt]
    exact (exp_lt_exp.mpr hCompare).le
  have hNear : 1 / 4 ≤ ε := by dsimp [ε]; linarith
  have hOuter : ε < 1 / 3 := by dsimp [ε]; linarith
  have hδEq : 1 - 3 * ε = δ := by dsimp only [ε]; ring
  have hLog : log δ = z := log_exp _
  have h := schwarzschild_deflection_strong_lower hNear hOuter
  rw [hδEq, hLog] at h
  change 1 ≤ schwarzschildDeflection ε
  dsimp only [z] at h
  linarith

end Coelestis.GeneralRelativity
