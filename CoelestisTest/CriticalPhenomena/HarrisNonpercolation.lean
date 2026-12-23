import Coelestis.CriticalPhenomena.HarrisNonpercolation
import PaperLib.Probability.Percolation.KestenSupercritical

/-!
# Checks for the ergodicity and Zhang-step lemmas toward Harris nonpercolation

Known answers for the horizontal bond shift, a witness that the shift hypotheses of the
ergodicity theorem hold together, an explicit two-bond instance of the equal-probability
square-root trick, and a supercritical instance of the almost-sure infinite cluster.
-/

namespace Coelestis.CriticalPhenomena

open MeasureTheory ProbabilityTheory SimpleGraph Combinatorics.Grid

/-- The horizontal bond `(0,0)–(1,0)` of the square lattice. -/
private def originHorizontalBond : gridGraphZ2.edgeSet :=
  ⟨s(((0 : ℤ), (0 : ℤ)), ((1 : ℤ), (0 : ℤ))),
    gridGraphZ2.mem_edgeSet.mpr (gridGraphZ2_adj_add_one_fst 0 0)⟩

/-- Known answer: shifting by three units moves `(0,0)–(1,0)` to `(3,0)–(4,0)`. -/
example : ((squareEdgeShift 3 originHorizontalBond : gridGraphZ2.edgeSet) : Sym2 (ℤ × ℤ)) =
    s(((3 : ℤ), (0 : ℤ)), ((4 : ℤ), (0 : ℤ))) := rfl

/-- Known answer: the zero shift fixes the bond. -/
example : squareEdgeShift 0 originHorizontalBond = originHorizontalBond := rfl

/-- The shift hypotheses hold together: shifts by `2` and `5` send the bond to different bonds. -/
example : squareEdgeShift 2 originHorizontalBond ≠ squareEdgeShift 5 originHorizontalBond :=
  fun h ↦ absurd (squareEdgeShift_orbit_injective originHorizontalBond h) (by decide)

/-- Non-vacuity of the ergodicity theorem: the sure event is shift invariant, with answer `1`. -/
example (p : unitInterval) :
    (gridGraphZ2.bondMeasure p).real Set.univ = 0 ∨
      (gridGraphZ2.bondMeasure p).real Set.univ = 1 :=
  square_bondMeasure_real_eq_zero_or_one_of_shift_invariant p MeasurableSet.univ
    (fun _ ↦ Set.preimage_univ)

/-- Two fair independent bonds: each is open with probability `1/2`, so the square-root trick
gives `P(at least one open) ≤ 3/4` (the exact value is `3/4`). -/
example : (bernoulliProdMeasure
      (fun _ : Fin 2 ↦ (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval))).real
      (⋃ j ∈ (Finset.univ : Finset (Fin 2)), {ω : Fin 2 → Bool | ω j = true}) ≤ 3 / 4 := by
  have h := one_sub_pow_card_le_of_isUpperSet_of_measureReal_eq
    (fun _ : Fin 2 ↦ (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) Finset.univ
    (A := fun j ↦ {ω : Fin 2 → Bool | ω j = true})
    (fun j _ ↦ by
      intro ω ω' hle h0
      exact Bool.eq_true_of_true_le (h0 ▸ hle j))
    (fun j _ ↦ Set.Countable.measurableSet (Set.to_countable _))
    (a := 1 / 2) (fun j _ ↦ by simp)
  have hcard : (Finset.univ : Finset (Fin 2)).card = 2 := by simp
  rw [hcard] at h
  have hquarter : ((1 : ℝ) - 1 / 2) ^ 2 = 1 / 4 := by norm_num
  linarith

/-- Non-vacuity of the union bound on the same two fair bonds. -/
example : 1 - ∑ j ∈ (Finset.univ : Finset (Fin 2)),
      (1 - (bernoulliProdMeasure
        (fun _ : Fin 2 ↦ (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval))).real
        {ω : Fin 2 → Bool | ω j = true}) ≤
    (bernoulliProdMeasure
      (fun _ : Fin 2 ↦ (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval))).real
      (⋂ j ∈ (Finset.univ : Finset (Fin 2)), {ω : Fin 2 → Bool | ω j = true}) :=
  one_sub_sum_le_measureReal_biInter _ Finset.univ
    (E := fun j ↦ {ω : Fin 2 → Bool | ω j = true})
    (fun _ _ ↦ Set.Countable.measurableSet (Set.to_countable _))

/-- Supercritical instance: at density `11/20` on `ℤ²` an infinite cluster exists almost surely. -/
example : ((intLatticeGraph 2).bondMeasure ⟨11 / 20, by norm_num⟩).real
    (intLatticeGraph 2).bondGlobalInfEvent = 1 :=
  bondMeasure_real_bondGlobalInfEvent_eq_one_of_bondTheta_pos _ _ 0
    bondTheta_intLatticeGraph_eleven_twentieths_pos

end Coelestis.CriticalPhenomena
