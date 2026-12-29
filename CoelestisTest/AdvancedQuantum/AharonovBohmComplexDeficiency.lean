import Coelestis.AdvancedQuantum.AharonovBohmComplexDeficiency

/-! Tests for QA-11.13–QA-11.16 (`AharonovBohmComplexDeficiency`). -/

set_option autoImplicit false

open Filter Set Metric MeasureTheory
open scoped Topology NNReal

namespace Coelestis.AdvancedQuantum

/-- Known answer (definition `abRadialKineticC`): at order `1` and `z = 0`, `f(r) = r` solves the
channel equation, `−r²·0 − r·1 + 1·r = 0`. -/
theorem abTestKineticC_linear (r : ℝ) :
    abRadialKineticC 1 (fun x : ℝ => (x : ℂ)) r = 0 * (r : ℂ) ^ 2 * (r : ℂ) := by
  have h1 : deriv (fun x : ℝ => (x : ℂ)) = fun _ => 1 := by
    funext x; simpa using ((hasDerivAt_id x).ofReal_comp).deriv
  simp [abRadialKineticC, h1]

/-- Witness (QA-11.16, `ν = 1/2 < 1`, `z = i`): a nonzero solution in `L²((0, ∞), r dr)`
exists (deficiency index `1`). -/
theorem abTestDeficiency_half : ∃ f : ℝ → ℂ,
    (∀ r, 0 < r → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
      abRadialKineticC (1 / 2) f r = Complex.I * (r : ℂ) ^ 2 * f r) ∧
    (∃ r, 0 < r ∧ f r ≠ 0) ∧ IntegrableOn (fun r => r * ‖f r‖ ^ 2) (Ioi 0) :=
  ((ab_channel_deficiency_indices (1 / 2) (by norm_num) Complex.I (by simp)).1).2
    (by norm_num)

/-- Witness (QA-11.14, QA-11.16, `ν = 1`, `z = i`): there is a nonzero solution that is square-integrable
near `∞`, and it is not in `L²((0, ∞), r dr)` (deficiency index `0`). -/
theorem abTestDeficiency_one : ∃ f : ℝ → ℂ,
    (∀ r, 0 < r → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
      abRadialKineticC 1 f r = Complex.I * (r : ℂ) ^ 2 * f r) ∧
    (∃ r, 0 < r ∧ f r ≠ 0) ∧ (∃ b : ℝ, IntegrableOn (fun r => r * ‖f r‖ ^ 2) (Ioi b)) ∧
    ¬ IntegrableOn (fun r => r * ‖f r‖ ^ 2) (Ioi 0) := by
  obtain ⟨f, hf, hne, hb, -⟩ := ab_channel_limit_point_infty_complex 1 Complex.I (by simp)
  refine ⟨f, hf, hne, hb, fun hL => ?_⟩
  have := ((ab_channel_deficiency_indices 1 zero_le_one Complex.I (by simp)).1).1 ⟨f, hf, hne, hL⟩
  norm_num at this

/-- Known answer (QA-11.15, `ν = 2`, `z = −i`): some solution is not in `L²((0, 1], r dr)`. -/
theorem abTestLimitPointZero_two :
    ¬ ∀ f : ℝ → ℂ,
      (∀ r, 0 < r → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
        abRadialKineticC 2 f r = -Complex.I * (r : ℂ) ^ 2 * f r) →
      IntegrableOn (fun r => r * ‖f r‖ ^ 2) (Ioc 0 1) := fun h =>
  absurd ((ab_channel_limit_circle_complex 2 (by norm_num) (-Complex.I)).1 h) (by norm_num)

/-- Witness (QA-11.13): at order `0`, `z = i`, the problem `f(1) = 1`, `f'(1) = i` has a global
solution. -/
theorem abTestComplexIVP : ∃ f : ℝ → ℂ,
    (∀ r, 0 < r → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
      abRadialKineticC 0 f r = Complex.I * (r : ℂ) ^ 2 * f r) ∧ f 1 = 1 ∧ deriv f 1 = Complex.I :=
  (ab_channel_complex_global_existence 0 Complex.I).1 1 one_pos 1 Complex.I

end Coelestis.AdvancedQuantum
