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
  have hClosed : IsClosed {p : X × E | a p.1 * ‖p.2‖ ^ 2 ≤ 1} :=
    isClosed_le ((ha.comp continuous_fst).mul (continuous_snd.norm.pow 2)) continuous_const
  have hCompact : IsCompact (K ×ˢ (Metric.closedBall (0 : E) (Real.sqrt (1 / c)))) :=
    hK.prod (isCompact_closedBall _ _)
  convert hCompact.inter_right hClosed using 1
  ext p
  constructor
  · rintro ⟨hp, hv⟩
    refine ⟨⟨hp, ?_⟩, hv⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsquare : ‖p.2‖ ^ 2 ≤ 1 / c := by
      apply (le_div_iff₀ hc).2
      exact (by
        simpa [mul_comm] using
          (mul_le_mul_of_nonneg_right (hLower p.1 hp) (sq_nonneg ‖p.2‖)).trans hv)
    calc
      ‖p.2‖ = Real.sqrt (‖p.2‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (1 / c) := Real.sqrt_le_sqrt hsquare
  · rintro ⟨⟨hp, _⟩, hv⟩
    exact ⟨hp, hv⟩

end Coelestis.GeneralRelativity
