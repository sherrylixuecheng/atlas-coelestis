import Coelestis.StatMech.WidomInsertion

/-!
# Tests for SM-18 · Widom test-particle insertion

At `β = 1`, the original configurations have weights 1 and 2. After insertion, the four
configuration weights are 1, 2, 2 and 2. The average insertion factor is therefore `7/6`.
-/

namespace Coelestis.StatMech

private noncomputable def originalEnergy (x : Bool) : ℝ :=
  if x then -Real.log 2 else 0

private noncomputable def insertedEnergy (p : Bool × Bool) : ℝ :=
  if p.1 || p.2 then -Real.log 2 else 0

private theorem insertionAverage_known :
    widomInsertionAverage 1 originalEnergy insertedEnergy = 7 / 6 := by
  have hExp : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  norm_num [widomInsertionAverage, widomPartition, Fintype.sum_bool,
    originalEnergy, insertedEnergy, hExp]

example :
    widomExcessChemicalPotential 1 originalEnergy insertedEnergy = -Real.log (7 / 6) := by
  rw [widom_excess_chemical_potential (by norm_num), insertionAverage_known]
  simp

end Coelestis.StatMech
