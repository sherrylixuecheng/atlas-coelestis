import Coelestis.AdvancedQuantum.AharonovBohmWeylEndpoints

/-! Tests for QA-11.10–QA-11.12 and the unnumbered results (`AharonovBohmWeylEndpoints`). -/

set_option autoImplicit false

open Filter Set Metric MeasureTheory
open scoped Topology NNReal

namespace Coelestis.AdvancedQuantum

/-- Known answer (QA-11.10): `J₁(k·)` (`k = 1`) is not in `L²((b, ∞), r dr)` for any `b`. -/
theorem abTestLimitPointInfty_J :
    ¬ ∃ b : ℝ, IntegrableOn (fun r => r * abBesselSeries 1 1 r ^ 2) (Ioi b) := by
  obtain ⟨hD, hD2, hR⟩ := abBesselSeries_solution 1 1 one_pos
  obtain ⟨R, -, -, hR0, -, -, -, -, hJ⟩ := abJ_setup 1 1 zero_le_one one_pos
  intro h
  have := (ab_channel_limit_point_infty 1 1 zero_le_one one_pos 0 le_rfl _
    (fun r hr => ⟨hD r hr, hD2 r hr, hR r hr⟩)).1 h (R / 2) (by linarith)
  exact hJ (R / 2) (by linarith) (by linarith) this

/-- Known answer (`ab_channel_limit_point_infty_zero_energy`, `ν = 2`, `k = 0`): `r²` solves the equation and `r · (r²)² = r⁵` is
not integrable near `∞`. -/
theorem abTestZeroEnergy_two :
    abRadialKinetic 2 (fun x : ℝ => x ^ (2 : ℝ)) 1 = 0 ^ 2 * 1 ^ 2 * (1 : ℝ) ^ (2 : ℝ) ∧
    ¬ IntegrableOn (fun r : ℝ => r * (r ^ (2 : ℝ)) ^ 2) (Ioi 0) :=
  ⟨((ab_channel_limit_point_infty_zero_energy 2 (by norm_num)).1 1 one_pos).2.2,
    (ab_channel_limit_point_infty_zero_energy 2 (by norm_num)).2 0⟩

/-- Witness (`ab_channel_global_existence`): at order `0`, `k = 1`, the problem `f(1) = 0`, `f'(1) = 1` has a global
solution, and it is not identically zero. -/
theorem abTestIVP_zero : ∃ f : ℝ → ℝ,
    (∀ r, 0 < r → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
      abRadialKinetic 0 f r = 1 ^ 2 * r ^ 2 * f r) ∧ f 1 = 0 ∧ deriv f 1 = 1 :=
  (ab_channel_global_existence 0 1 le_rfl one_pos).1 1 0 1 one_pos

/-- Known answer (`ab_channel_global_second_solution`, QA-11.11, integer order `2`): some global solution is not in
`L²((0, 1], r dr)` (limit point at the puncture, global form). -/
theorem abTestGlobalLimitPoint_two :
    ¬ ∀ f : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ f r) →
      (∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r) →
      (∀ r, 0 < r → abRadialKinetic 2 f r = 1 ^ 2 * r ^ 2 * f r) →
      IntegrableOn (fun r => r * f r ^ 2) (Ioc 0 1) := fun h =>
  absurd ((ab_channel_limit_circle_global 2 1 (by norm_num) one_pos).1 h) (by norm_num)

/-- Known answer (`ab_channel_global_second_solution`, order `0`): the global second solution grows like `−log r`. -/
theorem abTestGlobalLog_zero : ∃ Y : ℝ → ℝ,
    (∀ r, 0 < r → DifferentiableAt ℝ Y r ∧ DifferentiableAt ℝ (deriv Y) r ∧
      abRadialKinetic 0 Y r = 1 ^ 2 * r ^ 2 * Y r) ∧
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      c * (-Real.log r) ≤ |Y r| ∧ |Y r| ≤ C * (-Real.log r) := by
  obtain ⟨Y, hY, -, -, hlog, -⟩ := ab_channel_global_second_solution 0 1 le_rfl one_pos
  exact ⟨Y, hY, hlog rfl⟩

/-- Known answer (QA-11.12, order `0`): `J₀(k·)` is not in `L²((0, ∞), r dr)`. -/
theorem abTestNoL2_J0 :
    ¬ IntegrableOn (fun r => r * abBesselSeries 0 1 r ^ 2) (Ioi 0) := by
  obtain ⟨hD, hD2, hR⟩ := abBesselSeries_solution 0 1 one_pos
  obtain ⟨R, -, -, hR0, -, -, -, -, hJ⟩ := abJ_setup 0 1 le_rfl one_pos
  intro h
  have := ((ab_channel_weyl_classification 0 1 le_rfl one_pos).2.2.2 _
    (fun r hr => ⟨hD r hr, hD2 r hr, hR r hr⟩)).1 h (R / 2) (by linarith)
  exact hJ (R / 2) (by linarith) (by linarith) this

end Coelestis.AdvancedQuantum
