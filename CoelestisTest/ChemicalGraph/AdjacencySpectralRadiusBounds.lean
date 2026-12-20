import Coelestis.ChemicalGraph.AdjacencySpectralRadiusBounds

/-!
# Tests for the CG-14 extension · Mean degree ≤ λ_max ≤ maximum degree

1. **The hypotheses can hold together**: the only hypothesis beyond a finite simple graph is
   `Nonempty V`; it holds for the cyclopropenyl ring `K_3` on `Fin 3`, and both bounds apply.
2. **Known answers**: `λ_max(K_3) = 2` (Hückel levels `α + 2β`, `α - β`, `α - β`), and the
   edgeless graph on two vertices has `λ_max = 0`. Both are regular, so the mean-degree bound is
   attained.
-/

set_option autoImplicit false

namespace Coelestis.ChemicalGraph

open SimpleGraph

/-- Non-vacuity: both bounds for the cyclopropenyl skeleton `K_3`. -/
example :
    2 * ((⊤ : SimpleGraph (Fin 3)).edgeFinset.card : ℝ) / Fintype.card (Fin 3) ≤
        adjLambdaMax (⊤ : SimpleGraph (Fin 3)) ∧
      adjLambdaMax (⊤ : SimpleGraph (Fin 3)) ≤ (⊤ : SimpleGraph (Fin 3)).maxDegree :=
  ⟨averageDegree_le_adjLambdaMax _, adjLambdaMax_le_maxDegree _⟩

/-- Known answer: the top Hückel level of cyclopropenyl is `α + 2β`, i.e. `λ_max(K_3) = 2`. -/
example : adjLambdaMax (⊤ : SimpleGraph (Fin 3)) = 2 := by
  rw [adjLambdaMax_eq_of_isRegularOfDegree _ IsRegularOfDegree.top]
  norm_num

/-- Known answer: two isolated atoms have `λ_max = 0`. -/
example : adjLambdaMax (⊥ : SimpleGraph (Fin 2)) = 0 := by
  rw [adjLambdaMax_eq_of_isRegularOfDegree _ IsRegularOfDegree.bot]
  norm_num

/-- `K_3` attains the mean-degree bound, as a regular graph. -/
example :
    2 * ((⊤ : SimpleGraph (Fin 3)).edgeFinset.card : ℝ) / Fintype.card (Fin 3) =
      adjLambdaMax (⊤ : SimpleGraph (Fin 3)) :=
  (averageDegree_eq_adjLambdaMax_iff _).mpr ⟨_, IsRegularOfDegree.top⟩

end Coelestis.ChemicalGraph
