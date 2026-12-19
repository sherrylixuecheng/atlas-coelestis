import Mathlib

/-!
# GR-14 · Compact time-normalized causal initial data in a chart

On a compact set of base points, let a continuous positive chart
coefficient bound the squared norm of the spatial component of a
time-normalized causal velocity. A positive uniform lower bound on
that coefficient bounds all velocities. The closed causal constraint
inside the product of the compact base and the finite-dimensional
closed velocity ball is compact. The chosen chart time and uniform cone
inequality are assumptions, as is their realization at a causal bottleneck.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

open Set
/-- A closed cone inequality and a uniform timelike chart bound give compact initial data. -/
theorem hawking_penrose_compact_chart_initial_data {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Set X) (hK : IsCompact K) (a : X → ℝ) (ha : Continuous a)
    (c : ℝ) (hc : 0 < c) (hLower : ∀ x ∈ K, c ≤ a x) :
    IsCompact {p : X × E | p.1 ∈ K ∧ a p.1 * ‖p.2‖ ^ 2 ≤ 1} := by
  sorry

end Coelestis.GeneralRelativity
