import Coelestis.ManyBody.EtaPairTopEigenvalue
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Draft author: Claude Opus 5.6. Unbuilt. -/

/-! # MB-18: four sites with two pairs; the values are 3/2 and 1/6. -/

set_option autoImplicit false

namespace CoelestisTest.ManyBody

open Coelestis.ManyBody QM.ManyBody

example : etaPairOccupation 4 2 = 3 / 2 ∧ etaOffPairOccupation 4 2 = 1 / 6 ∧
    etaPairCoherence 4 2 = 1 / 3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [etaPairOccupation, etaOffPairOccupation, etaPairCoherence]

private def sign : Fin 4 → ℝ := ![1, -1, 1, -1]

private theorem sign_sq (i : Fin 4) : sign i ^ 2 = 1 := by
  fin_cases i <;> norm_num [sign]

example (x : Fin 4 → ℝ) := eta_pair_block_le (L := 4) (m := 2) (by norm_num) (by norm_num) sign x
  sign_sq

example : etaOffPairOccupation 4 2 ≤ etaPairOccupation 4 2 :=
  eta_off_pair_le (by norm_num) (by norm_num)

/-- At full filling the two values coincide. -/
example : etaOffPairOccupation 4 4 = etaPairOccupation 4 4 := by
  norm_num [etaPairOccupation, etaOffPairOccupation]

end CoelestisTest.ManyBody
