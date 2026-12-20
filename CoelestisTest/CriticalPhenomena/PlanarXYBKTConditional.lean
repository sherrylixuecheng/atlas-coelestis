import CoelestisStatements.CriticalPhenomena.PlanarXYBKTConditional

/-! Smoke tests for the conditional planar XY BKT certificate. -/

open Filter
open scoped Topology

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

example (correlation : ℝ → (ℤ × ℤ) → (ℤ × ℤ) → ℝ) (βc : ℝ)
    (hβc : 0 < βc)
    (hLimit : ∀ β : ℝ, 0 < β → ∀ x y,
      Tendsto (fun n => planarXYCorrelation n β x y) atTop (𝓝 (correlation β x y)))
    (hHigh : ∀ β : ℝ, 0 < β → β < βc → ∃ c : ℝ, 0 < c ∧
      ∀ x y, correlation β x y ≤ Real.exp (-c * planarXYRadius x y))
    (hLow : ∀ β : ℝ, βc ≤ β → ∀ x y, x ≠ y →
      1 / (8 * (planarXYRadius x y : ℝ)) ≤ correlation β x y) :
    ∃ certifiedβc : ℝ, 0 < certifiedβc := by
  obtain ⟨_, certifiedβc, hcertifiedβc, _, _, _⟩ :=
    planarXY_bkt_transition_conditional correlation βc hβc hLimit hHigh hLow
  exact ⟨certifiedβc, hcertifiedβc⟩

example : ∃ x : ℤ × ℤ, x ∈ planarXYBox 0 := by
  exact ⟨(0, 0), by decide⟩

end Coelestis.CriticalPhenomena
