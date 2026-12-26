import Coelestis.ManyBody.PureStateRankGap
import QM.ManyBody.EtaPairing
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Draft author: Claude Opus 5.6. Unbuilt. -/

/-! # MB-10: a two-electron pair state in four modes, and the ensemble occupations it excludes. -/

set_option autoImplicit false

namespace CoelestisTest.ManyBody

open Coelestis.ManyBody QM.ManyBody

/-- The normalized one-pair state on two sites has two particles, so its one-body rank is not
three. -/
example : (rdm1 (etaPairState 2 1)).rank ≠ 2 * 1 + 1 :=
  rdm1_rank_ne_succ (etaPairState_isNState (by norm_num))

/-- Occupations `(2/3, 2/3, 2/3)` satisfy the Pauli bounds and sum to two, but occupy three
modes. -/
example : (∀ i : Fin 3, (0 : ℝ) ≤ ![2 / 3, 2 / 3, 2 / 3] i ∧
    (![2 / 3, 2 / 3, 2 / 3] : Fin 3 → ℝ) i ≤ 1) ∧
    ∑ i, (![2 / 3, 2 / 3, 2 / 3] : Fin 3 → ℝ) i = 2 := by
  constructor
  · intro i
    fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_three]

end CoelestisTest.ManyBody
