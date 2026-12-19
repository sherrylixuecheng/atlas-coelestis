import PaperLib.Probability.Percolation.KestenSupercritical

namespace Coelestis.CriticalPhenomena

open SimpleGraph

/-- With all bonds closed, the origin has zero probability of an infinite cluster. -/
example : (intLatticeGraph 2).bondTheta 0 0 = 0 :=
  (intLatticeGraph 2).bondTheta_zero 0

/-- The quantitative supercritical theorem has a nontrivial admissible density. -/
example : (1 : ℝ) / 10 ≤ (intLatticeGraph 2).bondTheta ⟨11 / 20, by norm_num⟩ 0 := by
  have h := two_mul_sub_one_le_bondTheta_intLatticeGraph_two_at
    (p := ⟨11 / 20, by norm_num⟩) (by norm_num) 0
  norm_num at h ⊢
  exact h

end Coelestis.CriticalPhenomena
