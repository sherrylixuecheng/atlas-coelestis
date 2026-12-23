import PaperLib.Probability.Percolation.KestenSupercritical
import Coelestis.CriticalPhenomena.HarrisKesten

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

/-- CP-52 applied at a vertex other than the origin: no percolation at density `1/2`. -/
example : (intLatticeGraph 2).bondTheta ⟨1 / 2, by norm_num⟩ ![1, -2] = 0 :=
  harris_square_bondTheta_half_eq_zero ![1, -2]

/-- CP-52 applied at the origin: the critical bond density is `1/2`. -/
example : (intLatticeGraph 2).bondCritProb 0 = 1 / 2 :=
  harrisKesten_square_bondCritProb_eq_half 0

/-- The two halves combined with the supercritical bound: `θ` jumps strictly between the
critical density `1/2` and the density `11/20`. -/
example : (intLatticeGraph 2).bondTheta ⟨1 / 2, by norm_num⟩ 0 <
    (intLatticeGraph 2).bondTheta ⟨11 / 20, by norm_num⟩ 0 := by
  have hHalf := harris_square_bondTheta_half_eq_zero 0
  have hSuper := two_mul_sub_one_le_bondTheta_intLatticeGraph_two_at
    (p := ⟨11 / 20, by norm_num⟩) (by norm_num) 0
  norm_num at hSuper
  rw [hHalf]
  linarith

end Coelestis.CriticalPhenomena
