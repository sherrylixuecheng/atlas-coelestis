import Coelestis.SoftMatter.MaierSaupeBranch

set_option autoImplicit false

namespace CoelestisTest.SoftMatter

open Coelestis.SoftMatter

example : maierSaupeTwoNodes 0 ≠ maierSaupeTwoNodes 1 := by
  norm_num [maierSaupeTwoNodes]

example : maierSaupePartition maierSaupeTwoWeights maierSaupeTwoNodes 1 0 = 1 := by
  norm_num [maierSaupePartition, maierSaupeTwoWeights, maierSaupeTwoNodes, Fin.sum_univ_two]

example : ∃ a : ℝ, 0 < a ∧
    maierSaupeEnergy maierSaupeTwoWeights maierSaupeTwoNodes a 0 =
      maierSaupeEnergy maierSaupeTwoWeights maierSaupeTwoNodes a (1 / 2) := by
  refine ⟨8 * Real.log 2 / 3, ?_, maierSaupe_twoNode_equal_stationary_energy.2.2⟩
  exact div_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) (by norm_num)

end CoelestisTest.SoftMatter
