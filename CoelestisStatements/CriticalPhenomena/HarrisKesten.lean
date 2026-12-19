import PaperLib.Probability.Percolation.KestenSupercritical

/-!
# Harris–Kesten theorem (CP-17)

Each nearest-neighbor bond of the infinite square lattice is independently open with
probability `p`. For a vertex `x`, `bondTheta p x` is the probability that its open
cluster is infinite. `bondCritProb x` is the supremum of densities where that probability
is zero. Harris's critical nonpercolation statement and the Harris–Kesten threshold
equality concern this bond model.
-/

namespace Coelestis.CriticalPhenomena

open SimpleGraph

/-- At density `1/2`, the open cluster of a fixed vertex is almost surely finite. -/
theorem harris_square_bondTheta_half_eq_zero (x : Fin 2 → ℤ) :
    (intLatticeGraph 2).bondTheta ⟨1 / 2, by norm_num⟩ x = 0 := by
  sorry

/-- The critical probability of square-lattice Bernoulli bond percolation is `1/2`. -/
theorem harrisKesten_square_bondCritProb_eq_half (x : Fin 2 → ℤ) :
    (intLatticeGraph 2).bondCritProb x = 1 / 2 := by
  sorry

end Coelestis.CriticalPhenomena
