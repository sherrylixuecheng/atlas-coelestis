import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# BS-04 · On a connected Brillouin zone an unoccupied energy separates whole bands

Bands are continuous real functions on a preconnected space. If no band takes the value `μ`, the
intermediate value theorem puts every band wholly below or wholly above `μ`. With two degenerate
spin channels and any probability measure on the zone, the filling is then twice the number of
bands below `μ`. On a finite grid (a disconnected space) the same hypothesis does not suffice: the
one-band example in the existing BS-04 tests has filling one.

Bands sorted by energy may touch; only continuity is used. Interactions and spin-orbit coupling
are outside scope.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open MeasureTheory

/-- A continuous band avoiding `μ` lies on one side of it. -/
theorem band_separated_of_avoids {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    {ε : Z → ℝ} (hCont : Continuous ε) {μ : ℝ} (hAvoid : ∀ k, ε k ≠ μ) :
    (∀ k, ε k < μ) ∨ (∀ k, μ < ε k) := by
  by_contra hNot
  push Not at hNot
  obtain ⟨⟨k, hk⟩, ⟨k', hk'⟩⟩ := hNot
  obtain ⟨q, hq⟩ := mem_range_of_exists_le_of_exists_ge hCont ⟨k', hk'⟩ ⟨k, hk⟩
  exact hAvoid q hq

/-- With spin-degenerate continuous bands on a connected zone, a probability-measure filling at an
unoccupied energy is an even integer. -/
theorem connected_zone_even_filling {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] {b : ℕ}
    {ε : Fin b → Z → Fin 2 → ℝ} (hCont : ∀ n σ, Continuous fun k => ε n k σ)
    (hSpin : ∀ n k, ε n k 0 = ε n k 1) {μ : ℝ} (hAvoid : ∀ n k σ, ε n k σ ≠ μ) :
    ∃ m : ℕ, ∑ n, ∑ σ, P.real {k | ε n k σ < μ} = 2 * m := by
  classical
  have hBand (n : Fin b) : ∃ q : ℕ, ∑ σ, P.real {k | ε n k σ < μ} = 2 * q := by
    have hSame : {k | ε n k 1 < μ} = {k | ε n k 0 < μ} := by
      ext k
      simp only [Set.mem_setOf_eq, hSpin n k]
    rw [Fin.sum_univ_two, hSame]
    rcases band_separated_of_avoids (hCont n 0) (fun k => hAvoid n k 0) with hBelow | hAbove
    · have hUniv : {k | ε n k 0 < μ} = Set.univ := Set.eq_univ_of_forall hBelow
      refine ⟨1, ?_⟩
      rw [hUniv, probReal_univ]
      norm_num
    · have hEmpty : {k | ε n k 0 < μ} = ∅ :=
        Set.eq_empty_of_forall_notMem fun k hk => lt_asymm hk (hAbove k)
      refine ⟨0, ?_⟩
      rw [hEmpty, measureReal_empty]
      norm_num
  choose q hq using hBand
  refine ⟨∑ n, q n, ?_⟩
  simp_rw [hq]
  rw [← Finset.mul_sum]
  push_cast
  rfl

end Coelestis.SolidElectronic
