import Coelestis.Kinetics.ParameterRichMassAction

/-! # Tests: KN-20 (extension draft) · The parameter-rich counterexample network is stable under
mass action

Nonvacuity witnesses and known answers. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace CoelestisTest.Kinetics

open Coelestis.Kinetics Matrix

/-- Witness: the flux vector `(2, 3, 2, 2, 2)` is steady, so the hypotheses can hold together. -/
example : ∀ i, ∑ r, richStoich i r * (![2, 3, 2, 2, 2] : Fin 5 → ℝ) r = 0 := by
  intro i
  fin_cases i <;> norm_num [richStoich, Fin.sum_univ_succ]

/-- Known answer: at unit concentrations the first diagonal Jacobian entry is `−2`. -/
example : richMassActionJacobian ![2, 3, 2, 2, 2] (fun _ => 1) 0 0 = -2 := by
  norm_num [richMassActionJacobian, richStoich, richReactant, Fin.sum_univ_succ]

/-- Known answer: the coupling of species `1` (index `0`) to species `4` (index `3`) cancels. -/
example : richMassActionJacobian ![2, 3, 2, 2, 2] (fun _ => 1) 0 3 = 0 := by
  norm_num [richMassActionJacobian, richStoich, richReactant, Fin.sum_univ_succ]

end CoelestisTest.Kinetics
