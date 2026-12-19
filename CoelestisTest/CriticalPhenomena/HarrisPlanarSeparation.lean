import Coelestis.CriticalPhenomena.HarrisPlanarSeparation

/-! CP-17 · Known answers for the discrete crossing predicates and the planar separation lemma. -/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

open SimpleGraph Combinatorics.Grid

/-- The dual step `(0,0) — (1,0)` (plane points `(1/2,1/2)`, `(3/2,1/2)`) crosses the primal
vertical bond `(1,0) — (1,1)`. -/
example : DualCross (1, 0) (1, 1) (0, 0) (1, 0) := by decide

/-- It does not cross the parallel vertical bond `(0,0) — (0,1)`. -/
example : ¬ DualCross (0, 0) (0, 1) (0, 0) (1, 0) := by decide

/-- `DualCross` matches PaperLib's edge duality: the dual of the vertical bond `(1,0) — (1,1)` is
the horizontal dual bond `(0,0) — (1,0)`. -/
example : planarDualEdgeEquiv (vertGridEdge 1 0) = horizGridEdge 0 0 := by simp

/-- The rightward ray from the dual vertex `(0,0)` crosses the vertical bond `(1,0) — (1,1)` but
not `(0,0) — (0,1)`, which lies to its left. -/
example : RayCross (1, 0) (1, 1) (0, 0) ∧ ¬ RayCross (0, 0) (0, 1) (0, 0) := by decide

/-- The leftward ray from the primal vertex `(1,1)` crosses the vertical dual step
`(0,0) — (0,1)`. -/
example : LeftRayCross (0, 0) (0, 1) (1, 1) := by decide

/-- The local identity at a crossing pair. -/
example : zInd (RayCross (1, 0) (1, 1) (0, 0)) + zInd (RayCross (1, 0) (1, 1) (1, 0)) +
    zInd (DualCross (1, 0) (1, 1) (0, 0) (1, 0)) =
      zInd (LeftRayCross (0, 0) (1, 0) (1, 0)) + zInd (LeftRayCross (0, 0) (1, 0) (1, 1)) :=
  zhang_pair_identity (by decide) (by decide)

/-- The planar separation lemma holds for the box `[-3, 3]²`. -/
example : HarrisPlanarSeparation 3 := harrisPlanarSeparation 3

/-- CP-17 at the origin: `θ(1/2) = 0` and `p_c = 1/2`. -/
example : (intLatticeGraph 2).bondTheta harrisHalf 0 = 0 ∧
    (intLatticeGraph 2).bondCritProb 0 = 1 / 2 :=
  harrisKesten_square 0

end Coelestis.CriticalPhenomena
