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
  sorry

/-- With spin-degenerate continuous bands on a connected zone, a probability-measure filling at an
unoccupied energy is an even integer. -/
theorem connected_zone_even_filling {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] {b : ℕ}
    {ε : Fin b → Z → Fin 2 → ℝ} (hCont : ∀ n σ, Continuous fun k => ε n k σ)
    (hSpin : ∀ n k, ε n k 0 = ε n k 1) {μ : ℝ} (hAvoid : ∀ n k σ, ε n k σ ≠ μ) :
    ∃ m : ℕ, ∑ n, ∑ σ, P.real {k | ε n k σ < μ} = 2 * m := by
  sorry

end Coelestis.SolidElectronic
