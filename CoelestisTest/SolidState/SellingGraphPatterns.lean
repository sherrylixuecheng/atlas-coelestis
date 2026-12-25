import Coelestis.SolidState.SellingGraphPatterns

/-!
# Tests for the Selling-graph patterns (SS-11)

* Known answers: the standard cubic superbase `(-(e₀+e₁+e₂), e₀, e₁, e₂)` has the star Selling
  graph centred at `0`, which the transposition `(0 3)` turns into the
  star representative `sellingGraphRep 5`; the tetrahedral family `(1,1,1), (1,-1,-1), (-1,1,-1),
  (-1,-1,1)` has the complete graph `sellingGraphRep 0`; a single edge is not connected.
* Non-vacuity: the headline exhaustion applies to the cubic superbase, the orthogonal-basis
  theorem applies to its relabelling, and the transposition `(1 2)` of the cubic superbase
  satisfies the parameter-symmetry hypothesis of `sellingSymmetry_linearIsometry`.
-/

set_option autoImplicit false

namespace Coelestis.SolidState.SellingGraphPatternsTest

open Coelestis.SolidState
open scoped RealInnerProductSpace
open Submodule

private noncomputable def e (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1

private theorem inner_e (i j : Fin 3) : ⟪e i, e j⟫ = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h
    simp [e]
  · simp [e, EuclideanSpace.inner_single_left, h]

private theorem norm_e (i : Fin 3) : ‖e i‖ = 1 := by
  simp [e]

private theorem e_ne_zero (i : Fin 3) : e i ≠ 0 := by
  intro h
  have := norm_e i
  rw [h, norm_zero] at this
  exact zero_ne_one this

private noncomputable def stdBasis : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

private noncomputable def cubic : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![-(e 0 + e 1 + e 2), e 0, e 1, e 2]

private theorem cubic_isSuperbase : IsSuperbase (span ℤ (Set.range stdBasis)) cubic := by
  have h : superbaseOfBasis stdBasis = cubic := by
    funext k
    fin_cases k <;> simp [superbaseOfBasis, cubic, stdBasis, e]
  exact h ▸ superbaseOfBasis_isSuperbase stdBasis

private theorem cubic_obtuse : IsObtuseSuperbase cubic := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp_all [cubic, inner_add_left, inner_add_right, inner_e]

/-- Known answer: the cubic superbase has the star graph centred at vertex `0`. -/
theorem sellingGraph_cubic : sellingGraph cubic = ![true, true, true, false, false, false] := by
  funext k
  fin_cases k <;>
    simp [sellingGraph, sbFst, sbSnd, cubic, inner_add_left, inner_e, e_ne_zero]

/-- Known answer: relabelling by `(0 3)` gives the star representative. -/
example : relabelGraph (sellingGraph cubic) (Equiv.swap 0 3) = sellingGraphRep 5 := by
  rw [sellingGraph_cubic]
  decide

/-- Known answer: the tetrahedral family has all six inner products equal to `-1`. -/
example : sellingGraph ![e 0 + e 1 + e 2, e 0 - e 1 - e 2, -e 0 + e 1 - e 2, -e 0 - e 1 + e 2] =
    sellingGraphRep 0 := by
  funext k
  fin_cases k <;>
    simp [sellingGraph, sbFst, sbSnd, sellingGraphRep, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, inner_e, norm_e]

/-- Known answer: a single edge does not connect four vertices. -/
example : ¬ GraphConnected ![true, false, false, false, false, false] := by
  decide

/-- Non-vacuity of the headline exhaustion. -/
example : ∃ σ : Equiv.Perm (Fin 4), ∃ r : Fin 6,
    IsSuperbase (span ℤ (Set.range stdBasis)) (cubic ∘ σ) ∧ IsObtuseSuperbase (cubic ∘ σ) ∧
      sellingGraph (cubic ∘ σ) = sellingGraphRep r :=
  obtuse_superbase_selling_graph_cases stdBasis cubic_isSuperbase cubic_obtuse

/-- Non-vacuity of the orthogonal-basis theorem: the cubic superbase relabelled by `(0 3)`. -/
example : ∃ f : Fin 3 → EuclideanSpace ℝ (Fin 3),
    span ℤ (Set.range f) = span ℤ (Set.range stdBasis) ∧ ∀ i j, i ≠ j → ⟪f i, f j⟫ = 0 := by
  refine selling_three_zero_orthogonal_basis (cubic_isSuperbase.comp_perm (Equiv.swap 0 3))
    (r := 5) (Or.inr rfl) ?_
  rw [sellingGraph_comp cubic _ (Equiv.swap 0 3).injective, sellingGraph_cubic]
  funext k
  fin_cases k <;> decide

/-- Non-vacuity of the symmetry theorem: `(1 2)` preserves the cubic Selling parameters. -/
example : ∃ f : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
    (∀ i, f (cubic i) = cubic (Equiv.swap 1 2 i)) ∧
      (∀ x ∈ span ℤ (Set.range stdBasis), f x ∈ span ℤ (Set.range stdBasis)) ∧
      (∀ y ∈ span ℤ (Set.range stdBasis), ∃ x ∈ span ℤ (Set.range stdBasis), f x = y) := by
  refine sellingSymmetry_linearIsometry stdBasis cubic_isSuperbase _ ?_
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp_all [cubic, Equiv.swap_apply_def, inner_add_left, inner_add_right, inner_e, norm_e]

end Coelestis.SolidState.SellingGraphPatternsTest
