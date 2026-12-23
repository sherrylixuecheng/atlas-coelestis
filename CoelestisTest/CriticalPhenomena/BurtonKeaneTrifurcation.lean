import Coelestis.CriticalPhenomena.BurtonKeaneTrifurcation

/-! CP-17 · Burton–Keane: witnesses for the hypotheses and known answers for the definitions. -/

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

open MeasureTheory SimpleGraph Combinatorics.Grid

-- The hypotheses `0 < p < 1` of `burtonKeane_square` hold together at the critical density.
example : 0 < (harrisHalf : ℝ) ∧ (harrisHalf : ℝ) < 1 := by
  constructor <;> norm_num [harrisHalf]

example : (gridGraphZ2.bondMeasure harrisHalf).real (squareAtLeastInf 2) = 0 :=
  burtonKeane_square harrisHalf (by norm_num [harrisHalf]) (by norm_num [harrisHalf])

-- Known answers: the box `[-1, 1]²` has 9 vertices, the layer around it 16 = 8·1 + 8.
example : (bkBox 1).card = 9 := by rw [card_bkBox]; norm_num
example : (bkBox 2 \ bkBox 1).card = 8 * 1 + 8 := by
  rw [Finset.card_sdiff_of_subset (bkBox_subset_succ 1), card_bkBox, card_bkBox]; norm_num

-- Translations act by addition.
example : bkTranslate (1, 2) (0, 0) = (1, 2) := by simp [bkTranslate]

-- The counting lemma is sharp on the star with three leaves: the centre `0` is a branch point
-- relative to the leaves `{1, 2, 3}`, and `1 + 2 = 3`.
private def bkTestStarGraph : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun i j ↦ i = 0 ∧ j ≠ 0

example : IsBranchPoint bkTestStarGraph {1, 2, 3} 0 := by
  have hadj : ∀ j : Fin 4, j ≠ 0 → bkTestStarGraph.Adj 0 j := fun j hj ↦ by
    simp [bkTestStarGraph, hj, Ne.symm hj]
  -- every edge of the star contains `0`, so removing `0` isolates every vertex
  have hiso : ∀ x y : Fin 4, (bkAvoid bkTestStarGraph 0).Reachable x y → x = y := by
    intro x y ⟨w⟩
    cases w with
    | nil => rfl
    | cons h _ =>
      obtain ⟨hst, hx, hz⟩ := h
      simp only [bkTestStarGraph, SimpleGraph.fromRel_adj] at hst
      omega
  refine ⟨by decide, ![1, 2, 3], fun i ↦ hadj _ (by fin_cases i <;> decide),
    fun i ↦ ⟨![1, 2, 3] i, by fin_cases i <;> decide, Reachable.refl _⟩,
    fun i j hij hr ↦ hij ?_⟩
  have := hiso _ _ hr
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd this (by decide)

end Coelestis.CriticalPhenomena
