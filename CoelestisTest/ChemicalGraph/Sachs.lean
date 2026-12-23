import Coelestis.ChemicalGraph.Sachs
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Tests for CG-05 · Sachs' theorem

1. **The hypotheses can hold together** (the definitions are not vacuous): a single bond and the
   whole ring are Sachs subgraphs of the triangle `K₃` (cyclopropenyl skeleton); the open path
   `0 - 1 - 2` is not (its middle atom has two neighbours, its ends one); the coefficient theorems'
   size hypotheses hold for `K₃`.
2. **Known answers.** For `K₃` the characteristic polynomial is `x³ - 3x - 2` (eigenvalues
   `2, -1, -1`, the Hückel levels `α + 2β, α - β, α - β`). It is computed here directly from the
   3 × 3 determinant, and independently the Sachs corollaries give `a₂ = -|E| = -3` and
   `a₃ = -2 · (one triangle) = -2`; the two routes agree. On the definitions: a single bond has
   `c = 1`, `r = 0`, two vertices; the triangle has `c = 1`, `r = 1`, three vertices. For the
   4-cycle (cyclobutadiene skeleton, `x⁴ - 4x²`) `a₂ = -4` and `a₃ = 0` (no triangles).
-/

namespace Coelestis.ChemicalGraph.SachsTest

open SimpleGraph Polynomial Equiv Coelestis.ChemicalGraph

/-- Test 1a: a single bond of `K₃` is a Sachs subgraph. -/
example : IsSachsSubgraph (⊤ : SimpleGraph (Fin 3)) {s(0, 1)} := by
  refine ⟨?_, by decide, by decide⟩
  intro e he
  rw [Finset.coe_singleton, Set.mem_singleton_iff] at he
  subst he
  simp

/-- Test 1b: the whole ring of `K₃` (a 3-cycle) is a Sachs subgraph. -/
example : IsSachsSubgraph (⊤ : SimpleGraph (Fin 3)) {s(0, 1), s(1, 2), s(0, 2)} := by
  refine ⟨?_, by decide, by decide⟩
  intro e he
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at he
  rcases he with rfl | rfl | rfl <;> simp

/-- Test 1c: the open path `0 - 1 - 2` is not a Sachs subgraph (a path component is neither an
edge nor a cycle). -/
example : ¬ IsSachsSubgraph (⊤ : SimpleGraph (Fin 3)) {s(0, 1), s(1, 2)} := by
  intro h
  have := h.2.2 0 1 (by decide)
  revert this
  decide

/-- Test 1d: the size hypotheses of the coefficient theorems hold for `K₃`. -/
example : 3 ≤ Fintype.card (Fin 3) := by simp

/-- Test 2a: the characteristic polynomial of `K₃`, computed directly from the determinant. -/
private theorem charpoly_K3 :
    ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℤ).charpoly = X ^ 3 - 3 * X - 2 := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp
  ring

/-- Test 2b: `a₂ = -3` for `K₃` from Sachs' corollary (three edges) agrees with the direct
computation. -/
example : ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℤ).charpoly.coeff 1 = -3 := by
  have h := sachs_coeff_two (R := ℤ) (⊤ : SimpleGraph (Fin 3)) (by simp)
  rw [card_edgeFinset_top_eq_card_choose_two] at h
  simpa using h

example : (X ^ 3 - 3 * X - 2 : ℤ[X]).coeff 1 = -3 := by
  simp [coeff_X]

/-- Test 2c: `a₃ = -2` for `K₃` from Sachs' corollary (one triangle). -/
example : ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℤ).charpoly.coeff 0 = -2 := by
  have h := sachs_coeff_three (R := ℤ) (⊤ : SimpleGraph (Fin 3)) (by simp)
  have hc : ((⊤ : SimpleGraph (Fin 3)).cliqueFinset 3).card = 1 := by decide
  simpa [hc] using h

example : (X ^ 3 - 3 * X - 2 : ℤ[X]).coeff 0 = -2 := by
  simp [coeff_X]

/-- Test 2d: a single bond has `c = 1`, `r = 0` and two vertices. -/
example : sachsComponents ({s(0, 1)} : Finset (Sym2 (Fin 3))) = 1 ∧
    sachsCycles ({s(0, 1)} : Finset (Sym2 (Fin 3))) = 0 ∧
    (sachsVertices ({s(0, 1)} : Finset (Sym2 (Fin 3)))).card = 2 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  rw [← permEdges_swap h01, sachsComponents_permEdges, sachsCycles_permEdges,
    sachsVertices_permEdges]
  refine ⟨Perm.card_cycleType_eq_one.2 (Perm.isCycle_swap h01), ?_, by decide⟩
  simp [longCycles, swap_apply_self]

/-- Test 2e: the triangle has `c = 1`, `r = 1` and three vertices. -/
example : sachsComponents (permEdges (swap (0 : Fin 3) 1 * swap 1 2)) = 1 ∧
    sachsCycles (permEdges (swap (0 : Fin 3) 1 * swap 1 2)) = 1 ∧
    permEdges (swap (0 : Fin 3) 1 * swap 1 2) = {s(0, 1), s(1, 2), s(0, 2)} := by
  refine ⟨?_, ?_, by decide⟩
  · rw [sachsComponents_permEdges]; decide
  · rw [sachsCycles_permEdges]; decide

/-- Test 2f: the 4-cycle (cyclobutadiene skeleton, `x⁴ - 4x²`) has `a₂ = -4` and `a₃ = 0`. -/
example : ((cycleGraph 4).adjMatrix ℤ).charpoly.coeff 2 = -4 := by
  have h := sachs_coeff_two (R := ℤ) (cycleGraph 4) (by simp)
  have hc : (cycleGraph 4).edgeFinset.card = 4 := by decide
  simpa [hc] using h

example : ((cycleGraph 4).adjMatrix ℤ).charpoly.coeff 1 = 0 := by
  have h := sachs_coeff_three (R := ℤ) (cycleGraph 4) (by simp)
  have hc : ((cycleGraph 4).cliqueFinset 3).card = 0 := by decide
  simpa [hc] using h

end Coelestis.ChemicalGraph.SachsTest
