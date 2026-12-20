import CoelestisStatements.CriticalPhenomena.PlanarXYModel

/-!
# Conditional planar XY BKT regime certificate (CP-110)

This statement packages three supplied analytic estimates for the free-box planar
XY correlation together with a positive finite critical inverse temperature. The
correlation-limit hypothesis, high-temperature exponential bound, and
low-temperature inverse-radius bound are explicit inputs. No estimate is derived
from the XY Hamiltonian in this theorem.
-/

open Filter
open scoped Topology

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

/-- Supplied correlation estimates certify the stated two-regime BKT pattern. -/
theorem planarXY_bkt_transition_conditional
    (correlation : ℝ → (ℤ × ℤ) → (ℤ × ℤ) → ℝ) (βc : ℝ)
    (hβc : 0 < βc)
    (hLimit : ∀ β : ℝ, 0 < β → ∀ x y,
      Tendsto (fun n => planarXYCorrelation n β x y) atTop (𝓝 (correlation β x y)))
    (hHigh : ∀ β : ℝ, 0 < β → β < βc → ∃ c : ℝ, 0 < c ∧
      ∀ x y, correlation β x y ≤ Real.exp (-c * planarXYRadius x y))
    (hLow : ∀ β : ℝ, βc ≤ β → ∀ x y, x ≠ y →
      1 / (8 * (planarXYRadius x y : ℝ)) ≤ correlation β x y) :
    ∃ certifiedCorrelation : ℝ → (ℤ × ℤ) → (ℤ × ℤ) → ℝ, ∃ certifiedβc : ℝ,
      0 < certifiedβc ∧
      (∀ β : ℝ, 0 < β → ∀ x y,
        Tendsto (fun n => planarXYCorrelation n β x y) atTop
          (𝓝 (certifiedCorrelation β x y))) ∧
      (∀ β : ℝ, 0 < β → β < certifiedβc → ∃ c : ℝ, 0 < c ∧
        ∀ x y, certifiedCorrelation β x y ≤
          Real.exp (-c * planarXYRadius x y)) ∧
      (∀ β : ℝ, certifiedβc ≤ β → ∀ x y, x ≠ y →
        1 / (8 * (planarXYRadius x y : ℝ)) ≤ certifiedCorrelation β x y) := by
  sorry

end Coelestis.CriticalPhenomena
