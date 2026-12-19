import Coelestis.CriticalPhenomena.HarrisPlanarSeparation

/-!
# Harris–Kesten theorem (CP-17)

Each nearest-neighbor bond of the infinite square lattice is independently open with
probability `p`. For a vertex `x`, `bondTheta p x` is the probability that its open
cluster is infinite. `bondCritProb x` is the supremum of densities where that probability
is zero. Harris's critical nonpercolation statement and the Harris–Kesten threshold
equality concern this bond model.

**Proof.** Both statements are the two halves of `harrisKesten_square`
(`Coelestis.CriticalPhenomena.HarrisPlanarSeparation`): Zhang's argument, combining the arm
amplification of `HarrisArmBound`, Burton–Keane uniqueness for the primal and the dual
configuration (`BurtonKeaneTrifurcation`) and the discrete planar separation lemma
`harrisPlanarSeparation`. Catalogue id: CP-17.
-/

namespace Coelestis.CriticalPhenomena

open SimpleGraph

/-- At density `1/2`, the open cluster of a fixed vertex is almost surely finite. -/
theorem harris_square_bondTheta_half_eq_zero (x : Fin 2 → ℤ) :
    (intLatticeGraph 2).bondTheta ⟨1 / 2, by norm_num⟩ x = 0 :=
  (harrisKesten_square x).1

/-- The critical probability of square-lattice Bernoulli bond percolation is `1/2`. -/
theorem harrisKesten_square_bondCritProb_eq_half (x : Fin 2 → ℤ) :
    (intLatticeGraph 2).bondCritProb x = 1 / 2 :=
  (harrisKesten_square x).2

end Coelestis.CriticalPhenomena
