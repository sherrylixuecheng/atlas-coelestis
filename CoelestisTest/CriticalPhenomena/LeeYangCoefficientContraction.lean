import Coelestis.CriticalPhenomena.LeeYangCoefficientContraction

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

example : leeYangCoeffEval (∅ : Finset Empty) (fun _ => 1) (fun x => x.elim) = 1 := by
  simp [leeYangCoeffEval]

example : (1 : ℂ) + (0 : ℂ) * 0 + ((0 : ℂ) + 0) * 0 ≠ 0 :=
  leeYang_ferromagnetic_edge_stable 0 (by norm_num) (by norm_num) 0 0
    (by norm_num) (by norm_num)

end Coelestis.CriticalPhenomena
