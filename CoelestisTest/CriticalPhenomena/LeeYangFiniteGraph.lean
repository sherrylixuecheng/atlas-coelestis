import Coelestis.CriticalPhenomena.LeeYangFiniteGraph

/-! CP-08 · An isolated spin has a root at −1. A triangle has no root at 1/2. -/

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

example : leeYangCoeffEval Finset.univ
    (leeYangGraphWeight (∅ : Finset Unit) (fun _ => ()) (fun _ => ()) (fun _ => 0))
    (fun _ => -1) = 0 := by
  simp only [leeYangCoeffEval, leeYangGraphWeight, Finset.prod_empty, one_mul]
  rw [← Fintype.prod_sum (fun (_ : Unit) (b : Bool) => if b then (-1 : ℂ) else 1)]
  simp [Fintype.sum_bool]

example : leeYangCoeffEval Finset.univ
    (leeYangGraphWeight (Finset.univ : Finset (Fin 3)) id (fun i => i + 1)
      (fun _ => 1 / 2)) (fun _ => 1 / 2) ≠ 0 := by
  apply leeYang_finite_graph_stable
  · intro e _
    norm_num [Set.mem_Icc]
  · intro v
    norm_num [norm_div]

end Coelestis.CriticalPhenomena
