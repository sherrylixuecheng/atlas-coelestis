import Coelestis.Thermodynamics.HessLaw
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for Hess's law

Species `C, O₂, CO, CO₂` (indices `0, 1, 2, 3`), elements `C, O` with reference states graphite
and `O₂`. Illustrative enthalpies (kJ/mol, used only as numbers): `H(C) = H(O₂) = 0`,
`H(CO) = -110.5`, `H(CO₂) = -393.5`.

1. **Non-vacuity of `hess_path_independent`**: `C + ½ O₂ → CO` followed by `CO + ½ O₂ → CO₂`
   has the same net reaction as `C + O₂ → CO₂`, so the two pathways have equal total `Δ_rH`.
2. **Known answer**: `Δ_rH(CO + ½ O₂ → CO₂) = -283`.
3. **Known answer**: the formation enthalpy of an element in its reference state (`O₂`) is zero.
4. **Non-vacuity of `reactionEnthalpy_eq_sum_formation`**: `C + O₂ → CO₂` conserves `C` and `O`.
-/

namespace Coelestis.Thermodynamics.Test

open Coelestis.Thermodynamics

/-- Species enthalpies. -/
private noncomputable def H : Fin 4 → ℝ := ![0, 0, -110.5, -393.5]
/-- `C + ½ O₂ → CO`. -/
private noncomputable def ν₁ : Fin 4 → ℝ := ![-1, -1/2, 1, 0]
/-- `CO + ½ O₂ → CO₂`. -/
private noncomputable def ν₂ : Fin 4 → ℝ := ![0, -1/2, -1, 1]
/-- `C + O₂ → CO₂`. -/
private noncomputable def ν₃ : Fin 4 → ℝ := ![-1, -1, 0, 1]
/-- Moles of reference species of each element (`C`, then `O` as `O₂`) per mole of species. -/
private noncomputable def n : Fin 4 → Fin 2 → ℝ := ![![1, 0], ![0, 1], ![1, 1/2], ![1, 1]]
/-- Enthalpies of the reference states (graphite, `O₂`), equal to `H 0` and `H 1`. -/
private noncomputable def Href : Fin 2 → ℝ := ![0, 0]

/-- Test 1. -/
example : ∑ j : Fin 2, (1 : ℝ) * reactionEnthalpy H (![ν₁, ν₂] j) =
    ∑ j : Fin 1, (1 : ℝ) * reactionEnthalpy H (![ν₃] j) := by
  refine hess_path_independent H Finset.univ (fun _ => 1) ![ν₁, ν₂]
    Finset.univ (fun _ => 1) ![ν₃] ?_
  funext i
  fin_cases i <;> simp [Fin.sum_univ_two, ν₁, ν₂, ν₃]

/-- Test 2. -/
example : reactionEnthalpy H ν₂ = -283 := by
  simp [reactionEnthalpy, Fin.sum_univ_four, H, ν₂]
  norm_num

/-- Test 3. -/
example : formationEnthalpy H Href n 1 = 0 := by
  simp [formationEnthalpy, Fin.sum_univ_two, H, n, Href]

/-- Test 4. -/
example : reactionEnthalpy H ν₃ = ∑ i, ν₃ i * formationEnthalpy H Href n i := by
  refine reactionEnthalpy_eq_sum_formation H _ n ν₃ ?_
  intro e
  fin_cases e <;> simp [Fin.sum_univ_four, ν₃, n]

end Coelestis.Thermodynamics.Test
