import Coelestis.SolidState.SellingHolohedryCount

/-!
# Tests for the orders of lattice point groups (SS-11)

* Known answer: the star superbase `(e₂, e₀, e₁, -(e₀+e₁+e₂))` of `ℤ³` has Selling parameters
  `0, 0, 1, 0, 1, 1`, hence colouring `0, 0, 2, 0, 2, 2`; the order theorem gives the holohedry
  order `48` of `ℤ³` (the cubic group `Oₕ`), so its lattice system is cubic.
-/

set_option autoImplicit false

namespace Coelestis.SolidState.SellingHolohedryCountTest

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

private theorem star_param :
    sellingParam star = fun m => (![0, 0, 1, 0, 1, 1] : Fin 6 → ℝ) m := by
  funext m
  fin_cases m <;>
    simp [sellingParam, sbFst, sbSnd, star, inner_add_right, inner_e, norm_e]

private theorem color_eq (m k : Fin 6) (hk : sellingParam star k = sellingParam star m)
    (hmin : ∀ n : Fin 6, sellingParam star n = sellingParam star m → k ≤ n) :
    sellingColor star m = k.val := by
  unfold sellingColor
  congr 1
  exact le_antisymm (Finset.min'_le _ _ (by simpa using hk))
    (Finset.le_min' _ _ _ fun n hn => hmin n (by simpa using hn))

private theorem star_color :
    sellingColor star = fun m => (![0, 0, 2, 0, 2, 2] : Fin 6 → ℕ) m := by
  funext m
  fin_cases m
  · exact color_eq 0 0 rfl fun n _ => Fin.zero_le n
  · exact color_eq 1 0 (by rw [star_param]; norm_num) fun n _ => Fin.zero_le n
  · refine color_eq 2 2 rfl fun n hn => ?_
    rw [star_param] at hn
    fin_cases n <;> first | decide | (norm_num at hn)
  · exact color_eq 3 0 (by rw [star_param]; norm_num) fun n _ => Fin.zero_le n
  · refine color_eq 4 2 (by rw [star_param]; norm_num) fun n hn => ?_
    rw [star_param] at hn
    fin_cases n <;> first | decide | (norm_num at hn)
  · refine color_eq 5 2 (by rw [star_param]; norm_num) fun n hn => ?_
    rw [star_param] at hn
    fin_cases n <;> first | decide | (norm_num at hn)

private theorem card_cubic : Nat.card (LatticeIsometry (span ℤ (Set.range stdBasis))) = 48 := by
  rw [card_latticeIsometry_eq_holCount stdBasis star_isSuperbase star_obtuse 5 star_graph,
    star_color]
  decide +kernel

/-- Known answer: the holohedry of `ℤ³` has order `48`. -/
example : Nat.card (LatticeIsometry (span ℤ (Set.range stdBasis))) = 48 := card_cubic

/-- Known answer: `ℤ³` belongs to the cubic lattice system. -/
example : Nat.card (LatticeIsometry (span ℤ (Set.range stdBasis))) =
    LatticeSystem.cubic.holohedryOrder := card_cubic

/-- Non-vacuity of the order bound on `ℤ³`. -/
example : Nat.card (LatticeIsometry (span ℤ (Set.range stdBasis))) ∈ [2, 4, 8, 12, 16, 24, 48] :=
  card_latticeIsometry_mem stdBasis

end Coelestis.SolidState.SellingHolohedryCountTest
