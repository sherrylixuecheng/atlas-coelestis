import Coelestis.AdvancedQuantum.AharonovBohmIntegerOrder

/-! Tests for QA-11.9 and the unnumbered results (`AharonovBohmIntegerOrder`). -/

set_option autoImplicit false

open Filter Set MeasureTheory
open scoped Topology

namespace Coelestis.AdvancedQuantum

/-- Witness: `J₀(k·)` (here `k = 1`) satisfies the hypotheses of QA-11.9 at order `0`. -/
theorem abTest_order_zero_solution :
    (∀ r, 0 < r → DifferentiableAt ℝ (abBesselSeries 0 1) r) ∧
    (∀ r, 0 < r → DifferentiableAt ℝ (deriv (abBesselSeries 0 1)) r) ∧
    (∀ r, 0 < r → abRadialKinetic 0 (abBesselSeries 0 1) r =
      1 ^ 2 * r ^ 2 * abBesselSeries 0 1 r) :=
  abBesselSeries_solution 0 1 one_pos

/-- Known answer (order `0`, limit circle): every solution near the puncture is in `L²(r dr)`. -/
theorem abTestLimitCircle_zero :
    ∀ T, 0 < T → ∀ f : ℝ → ℝ,
      (∀ r, 0 < r → r < T → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
        abRadialKinetic 0 f r = 1 ^ 2 * r ^ 2 * f r) →
      ∃ ε, 0 < ε ∧ IntegrableOn (fun r => r * f r ^ 2) (Ioc 0 ε) :=
  (ab_channel_limit_point_circle_all 0 1 le_rfl one_pos).1.2 one_pos

/-- Known answer (integer order `2`, limit point): some solution near the puncture is not in
`L²(r dr)`. -/
theorem abTestLimitPoint_two :
    ¬ ∀ T, 0 < T → ∀ f : ℝ → ℝ,
      (∀ r, 0 < r → r < T → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
        abRadialKinetic 2 f r = 1 ^ 2 * r ^ 2 * f r) →
      ∃ ε, 0 < ε ∧ IntegrableOn (fun r => r * f r ^ 2) (Ioc 0 ε) := fun h =>
  absurd ((ab_channel_limit_point_circle_all 2 1 (by norm_num) one_pos).1.1 h) (by norm_num)

/-- Known answer (integer flux `α = 0`): channel `0` is limit circle, channel `1` is not. -/
theorem abTestIntegerFlux_zero :
    (∀ T, 0 < T → ∀ f : ℝ → ℝ,
      (∀ r, 0 < r → r < T → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
        abRadialKinetic |((0 : ℤ) : ℝ) - ((0 : ℤ) : ℝ)| f r = 1 ^ 2 * r ^ 2 * f r) →
      ∃ ε, 0 < ε ∧ IntegrableOn (fun r => r * f r ^ 2) (Ioc 0 ε)) ∧
    ¬ (∀ T, 0 < T → ∀ f : ℝ → ℝ,
      (∀ r, 0 < r → r < T → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
        abRadialKinetic |((1 : ℤ) : ℝ) - ((0 : ℤ) : ℝ)| f r = 1 ^ 2 * r ^ 2 * f r) →
      ∃ ε, 0 < ε ∧ IntegrableOn (fun r => r * f r ^ 2) (Ioc 0 ε)) :=
  ⟨(ab_integer_flux_limit_circle_channel 0 0 1 one_pos).2 rfl,
    fun h => absurd ((ab_integer_flux_limit_circle_channel 0 1 1 one_pos).1 h) (by norm_num)⟩

/-- Known answer (order `0`, Friedrichs): `J₀(k·)` is bounded on `(0, 1]` and has finite energy
form `∫₀¹ r J₀'² dr`. -/
theorem abTestFormDomain_zero :
    (∃ C, ∀ r, 0 < r → r ≤ 1 → |abBesselSeries 0 1 r| ≤ C) ∧
    IntegrableOn (fun r => r * deriv (abBesselSeries 0 1) r ^ 2 +
      0 ^ 2 * (abBesselSeries 0 1 r ^ 2 / r)) (Ioc 0 1) := by
  obtain ⟨hD, hD2, hR⟩ := abBesselSeries_solution 0 1 one_pos
  have h := ab_channel_form_domain_all 0 1 le_rfl one_pos _ hD hD2 hR
  exact ⟨h.1.2 ⟨1, fun r _ => (one_mul _).symm⟩, h.2.1.2 ⟨1, fun r _ => (one_mul _).symm⟩⟩

/-- Known answer (order `0`): the logarithmic second solution is unbounded near the puncture
yet square-integrable there. -/
theorem abTestLogSolution :
    ∃ R : ℝ, 0 < R ∧ ∃ y : ℝ → ℝ,
      Tendsto (fun r => |y r|) (𝓝[>] 0) atTop ∧
      ∃ ε, 0 < ε ∧ IntegrableOn (fun r => r * y r ^ 2) (Ioc 0 ε) := by
  obtain ⟨R, hR, y, -, -, hT, hI, -⟩ := ab_channel_log_solution 1 one_pos
  exact ⟨R, hR, y, hT, hI⟩

end Coelestis.AdvancedQuantum
