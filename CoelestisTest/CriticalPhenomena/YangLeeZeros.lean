import Coelestis.CriticalPhenomena.YangLeeZeros

namespace Coelestis.CriticalPhenomena

open Filter Metric
open scoped Topology

-- The normalized independent-site partition polynomial per site is 1 + z,
-- whose root is at the edge of the chosen zero-free disk.
example (z : ℂ) : yangLeePartition (fun _ : Fin 1 => (-1 : ℂ)) z = 1 + z := by
  simp [yangLeePartition, div_neg]

example : yangLeeCoeff (fun _ : Fin 1 => (-1 : ℂ)) 1 1 = 1 := by
  norm_num [yangLeeCoeff]

-- A zero entry is ignored by division in Lean and is not a polynomial zero.
example (z : ℂ) : yangLeePartition (fun _ : Fin 1 => (0 : ℂ)) z = 1 := by
  simp [yangLeePartition]

example : ‖(0 : ℂ)‖ < 1 ∧ yangLeePartition (fun _ : Fin 1 => (0 : ℂ)) 0 ≠ 0 := by
  norm_num [yangLeePartition]

example : yangLeePartition (fun _ : Fin 1 => (-1 : ℂ)) (-1) = 0 := by
  norm_num [yangLeePartition]

-- A repeated one-site family supplies explicit, compatible hypotheses and a limit.
example :
    ∃ P : ℂ → ℂ, AnalyticOnNhd ℂ P (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, (P z).re = Real.log ‖1 + z‖ := by
  let roots (_ : ℕ) (_ : Fin 1) : ℂ := -1
  let c (k : ℕ) := yangLeeCoeff (roots 0) 1 k
  obtain ⟨P, hP, hconv⟩ := yangLee_analyticPressure roots (fun _ => 1) c
    (M := 1) (Eventually.of_forall fun _ => by norm_num)
    (Eventually.of_forall fun _ _ => by simp [roots])
    (fun _ => tendsto_const_nhds)
  refine ⟨P, hP, fun z hz => ?_⟩
  have h := hconv z hz
  simp only [roots, yangLeePartition, Fin.prod_univ_one, div_neg, div_one, sub_neg_eq_add,
    one_mul] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

end Coelestis.CriticalPhenomena
