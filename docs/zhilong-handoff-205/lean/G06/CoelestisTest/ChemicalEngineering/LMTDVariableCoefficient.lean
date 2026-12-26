import Coelestis.ChemicalEngineering.LMTDVariableCoefficient

/-!
Tests for `Coelestis.ChemicalEngineering.LMTDVariableCoefficient` (catalogue id CE-04).
Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.ChemicalEngineering.Test

open Coelestis.ChemicalEngineering

open ChemPaperLib.ChemicalEngineering.HeatExchangerLMTD

/-- Non-vacuity: zero coefficient, constant temperatures, unit driving force. -/
example : 0 < (1 : ℝ) - 0 ∧
    ∫ _a in (0 : ℝ)..1, (0 : ℝ) * (1 - 0) =
      (∫ _a in (0 : ℝ)..1, (0 : ℝ)) * logMean (1 - 0) (1 - 0) :=
  exchanger_duty_eq_logMean (fun _ => 0) (fun _ => 1) (fun _ => 0) 1 1 1 continuous_const
    (fun a => (hasDerivAt_const a (1 : ℝ)).congr_deriv (by ring))
    (fun a => (hasDerivAt_const a (0 : ℝ)).congr_deriv (by ring)) (by norm_num)

/-- The log mean of equal differences is their common value. -/
example : logMean 5 5 = 5 := by
  simp [logMean]

end Coelestis.ChemicalEngineering.Test
