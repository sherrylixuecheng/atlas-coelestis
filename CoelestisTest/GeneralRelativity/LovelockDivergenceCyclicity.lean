import Coelestis.GeneralRelativity.LovelockDivergenceCyclicity

/-! GR-15 · A nonzero two-coordinate coefficient and a repeated-index check. -/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

private def mixedCoefficient (i j k : Fin 2) : ℝ :=
  if i = 0 ∧ j = 1 ∧ k = 1 then 2
  else if (i = 1 ∧ j = 0 ∧ k = 1) ∨ (i = 1 ∧ j = 1 ∧ k = 0) then -1
  else 0

example : mixedCoefficient 0 1 1 = 2 := by
  norm_num [mixedCoefficient]

example : mixedCoefficient 0 1 1 + mixedCoefficient 1 1 0 + mixedCoefficient 1 0 1 = 0 := by
  apply lovelock_cyclic_of_third_jet_divergence
  · intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [mixedCoefficient]
  · intro V hSym
    simp [Fin.sum_univ_two, mixedCoefficient]
    linarith only [(hSym 0 1 1).1, (hSym 1 0 1).2]

end Coelestis.GeneralRelativity
