import Coelestis.SolidState.SellingDeloneClosure

/-!
# Tests for the Delone class of obtuse superbases (SS-11)

* Non-vacuity of the headline theorem: the cubic superbase `(-(e₀+e₁+e₂), e₀, e₁, e₂)` and its
  Delone move at `(1, 2)` are both obtuse superbases of `ℤ³`, so the theorem applies to them.
* Known answer for the converse: two Delone moves (at `(1, 2)`, then `(2, 3)`) take the cubic
  superbase, whose Selling graph is a star, to `(-e₂, e₁ - e₀, -e₁, e₀ + e₂)`, whose Selling graph
  is the path `0-3-1-2`; the converse theorem shows it is an obtuse superbase of `ℤ³`.
* Known answer for the class lemma: `e₀ + e₁` is not twice a vector of `ℤ³`.
* Non-vacuity of the isometry statement with the inversion `x ↦ -x`.
* Known answer for the table: for the star superbase `(e₂, e₀, e₁, -(e₀+e₁+e₂))` of `ℤ³` (Selling
  graph: representative 5), the second listed family is `(-e₂, e₀, e₁ + e₂, -(e₀ + e₁))`, an obtuse
  superbase of `ℤ³`; and the listing theorem applies to it.
-/

set_option autoImplicit false

namespace Coelestis.SolidState.SellingDeloneClosureTest

open Coelestis.SolidState
open scoped RealInnerProductSpace
open Submodule

private noncomputable def e (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1

private theorem inner_e (i j : Fin 3) : ⟪e i, e j⟫ = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h
    simp [e]
  · simp [e, EuclideanSpace.inner_single_left, h]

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

private theorem cubic_zero : ⟪cubic 1, cubic 2⟫ = 0 := by
  simp [cubic, inner_e]

/-- Non-vacuity: the headline theorem applies to two distinct obtuse superbases of `ℤ³`. -/
example : DeloneReach cubic (sellingMove cubic 1 2) := by
  obtain ⟨h1, h2, _⟩ :=
    obtuse_superbase_not_unique_of_inner_eq_zero stdBasis cubic_isSuperbase cubic_obtuse
      (by decide) cubic_zero
  exact obtuse_superbase_deloneReach stdBasis cubic_isSuperbase cubic_obtuse h1 h2

private theorem move_eq : sellingMove cubic 1 2 = ![-(e 1 + e 2), -e 0, e 1, e 0 + e 2] := by
  funext k
  fin_cases k <;> simp [sellingMove, cubic] <;> abel

/-- Known answer: two Delone moves from the cubic (star) superbase give the path superbase
`(-e₂, e₁ - e₀, -e₁, e₀ + e₂)`, an obtuse superbase of `ℤ³`. -/
example : IsSuperbase (span ℤ (Set.range stdBasis)) ![-e 2, e 1 - e 0, -e 1, e 0 + e 2] ∧
    IsObtuseSuperbase ![-e 2, e 1 - e 0, -e 1, e 0 + e 2] := by
  have hZero2 : ⟪sellingMove cubic 1 2 2, sellingMove cubic 1 2 3⟫ = 0 := by
    rw [move_eq]
    simp [inner_add_right, inner_e]
  have hReach : DeloneReach cubic (sellingMove (sellingMove cubic 1 2) 2 3) :=
    (DeloneReach.refl.move (by decide) cubic_zero).move (by decide) hZero2
  have hEq : sellingMove (sellingMove cubic 1 2) 2 3 = ![-e 2, e 1 - e 0, -e 1, e 0 + e 2] := by
    rw [move_eq]
    funext k
    fin_cases k <;> simp [sellingMove] <;> abel
  rw [← hEq]
  exact hReach.isSuperbase_isObtuse cubic_isSuperbase cubic_obtuse

/-- Known answer for the classes modulo `2ℤ³`: `e₀ + e₁` is not twice a lattice vector. -/
example : ¬ ∃ x ∈ span ℤ (Set.range stdBasis), e 0 + e 1 = (2 : ℝ) • x := by
  have h := sellingComb_not_mem_two_smul stdBasis cubic_isSuperbase ![0, 1, 1, 0]
    (by intro i; fin_cases i <;> simp) ⟨0, 1, by simp⟩
  have hc : sellingComb cubic ![0, 1, 1, 0] = e 0 + e 1 := by
    simp [sellingComb, Fin.sum_univ_four, cubic]
  rwa [hc] at h

private noncomputable def negIso : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (LinearIsometryEquiv.neg ℝ).toLinearIsometry

/-- Non-vacuity of the isometry statement, with the inversion `x ↦ -x` of `ℤ³`. -/
example : DeloneReach cubic (negIso ∘ cubic) :=
  lattice_isometry_deloneReach stdBasis cubic_isSuperbase cubic_obtuse negIso
    (fun x hx => by simpa [negIso] using neg_mem hx)
    (fun y hy => ⟨-y, neg_mem hy, by simp [negIso]⟩)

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

/-- Known answer: the second listed family for the star graph is `(-e₂, e₀, e₁ + e₂, -(e₀ + e₁))`,
an obtuse superbase of `ℤ³`. -/
example : IsSuperbase (span ℤ (Set.range stdBasis)) ![-e 2, e 0, e 1 + e 2, -(e 0 + e 1)] ∧
    IsObtuseSuperbase ![-e 2, e 0, e 1 + e 2, -(e 0 + e 1)] := by
  have h := superbaseTable_isObtuse star_isSuperbase star_obtuse 5 star_graph
    ![![0, 1, 1, 1], ![0, 1, 0, 0], ![0, -1, 0, -1], ![0, -1, -1, 0]] (by decide)
  have hEq : (fun k => sellingComb star
      ((![![0, 1, 1, 1], ![0, 1, 0, 0], ![0, -1, 0, -1], ![0, -1, -1, 0]] : Fin 4 → Fin 4 → ℤ) k)) =
      ![-e 2, e 0, e 1 + e 2, -(e 0 + e 1)] := by
    funext k
    fin_cases k <;> simp [sellingComb, Fin.sum_univ_four, star] <;> abel
  rwa [hEq] at h

/-- Non-vacuity of the listing theorem: it applies to the cubic superbase relative to the star. -/
example : ∃ x ∈ superbaseTable 5, ∃ σ : Equiv.Perm (Fin 4),
    cubic = (fun k => sellingComb star (x (σ k))) ∨
      cubic = -(fun k => sellingComb star (x (σ k))) :=
  obtuse_superbase_mem_superbaseTable stdBasis star_isSuperbase star_obtuse cubic_isSuperbase
    cubic_obtuse 5 star_graph

end Coelestis.SolidState.SellingDeloneClosureTest
