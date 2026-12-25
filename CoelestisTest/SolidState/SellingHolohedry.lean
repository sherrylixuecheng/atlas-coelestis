import Coelestis.SolidState.SellingHolohedry

/-!
# Tests for the holohedry through obtuse superbases (SS-11)

* Known answer: for the star superbase `(e₂, e₀, e₁, -(e₀+e₁+e₂))` of `ℤ³`, swapping its first two
  vectors keeps every Selling parameter, so exactly one lattice isometry realises the swap.
* Known answer through the table: the global sign `-v` is the first listed family with the sign `-`,
  and it has the same Selling parameters, so it is `f ∘ v` for a lattice isometry `f` (the
  inversion).
-/

set_option autoImplicit false

namespace Coelestis.SolidState.SellingHolohedryTest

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

private noncomputable def star : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![e 2, e 0, e 1, -(e 0 + e 1 + e 2)]

private theorem star_eq : star = cubic ∘ Equiv.swap 0 3 := by
  funext k
  fin_cases k <;> simp [star, cubic, Equiv.swap_apply_def]

private theorem star_isSuperbase : IsSuperbase (span ℤ (Set.range stdBasis)) star := by
  rw [star_eq]
  exact cubic_isSuperbase.comp_perm _

private theorem star_obtuse : IsObtuseSuperbase star := by
  intro i j hij
  rw [star_eq]
  exact cubic_obtuse _ _ (by simpa using hij)

private theorem e_ne_zero (i : Fin 3) : e i ≠ 0 := by
  intro h
  have := inner_e i i
  simp [h] at this

private theorem star_graph : sellingGraph star = sellingGraphRep 5 := by
  funext m
  fin_cases m <;>
    simp [sellingGraph, sellingGraphRep, sbFst, sbSnd, star, inner_add_right, inner_e,
      e_ne_zero]

/-- Known answer: the swap of the first two star vectors is realised by a unique lattice isometry. -/
example : ∃! f : LatticeIsometry (span ℤ (Set.range stdBasis)), f.1 ∘ star = star ∘ Equiv.swap 0 1 :=
  existsUnique_latticeIsometry stdBasis star_isSuperbase (star_isSuperbase.comp_perm _)
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [star, Equiv.swap_apply_def, inner_add_left, inner_add_right, inner_e, norm_e])

private theorem table_first :
    (fun k => sellingComb star
      ((![![0, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] : Fin 4 → Fin 4 → ℤ)
        ((1 : Equiv.Perm (Fin 4)) k))) = star := by
  funext k
  fin_cases k <;> simp [sellingComb, Fin.sum_univ_four, star]
  abel

/-- Known answer through the table: `-star` is `f ∘ star` for a lattice isometry `f`. -/
example : ∃ f : LatticeIsometry (span ℤ (Set.range stdBasis)), -star = f.1 ∘ star := by
  refine (latticeIsometry_iff_table stdBasis star_isSuperbase star_obtuse 5 star_graph).2
    ⟨⟨![![0, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]], by decide, 1,
      Or.inr (by rw [table_first])⟩, ?_⟩
  intro i j _
  simp [inner_neg_left, inner_neg_right]

end Coelestis.SolidState.SellingHolohedryTest
