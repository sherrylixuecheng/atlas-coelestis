import Coelestis.Plasma.VlasovCasimirTransport

/-!
Tests for PL-70: free streaming at unit speed on the line. The
characteristics are the translations x ↦ x + t, which preserve Lebesgue
measure, and f(t, x) = x - t solves ∂ₜf + ∂ₓf = 0.
-/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.Plasma

/-- The characteristic flow of unit-speed transport: translation by `t`. -/
private noncomputable def translationFlow (t : ℝ) : ℝ ≃ᵐ ℝ := MeasurableEquiv.addRight t

/-- The travelling-wave solution f(t, x) = x - t as a continuous linear map. -/
private noncomputable def transportCLM : ℝ × ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ

private lemma translationFlow_zero (x : ℝ) : translationFlow 0 x = x := by
  simp [translationFlow]

private lemma translationFlow_preserving (t : ℝ) :
    MeasurePreserving (translationFlow t) volume volume := by
  simp only [translationFlow, MeasurableEquiv.coe_addRight]
  exact measurePreserving_add_right volume t

private lemma translationFlow_deriv (t x : ℝ) :
    HasDerivAt (fun s => translationFlow s x) 1 t := by
  simp only [translationFlow, MeasurableEquiv.coe_addRight]
  simpa using (hasDerivAt_id t).const_add x

private lemma transportCLM_pde : transportCLM (1, 1) = 0 := by
  simp [transportCLM]

/-- Known answer: f(3, 5) = 5 - 3 = 2. -/
example : transportCLM (3, 5) = 2 := by
  norm_num [transportCLM]

/-- Non-vacuity of `vlasov_casimir_by_characteristics` with every hypothesis
discharged: the Gaussian Casimir integral of the travelling wave is constant in time. -/
example (t : ℝ) :
    (∫ x : ℝ, Real.exp (-(transportCLM (t, x) ^ 2))) =
      ∫ x : ℝ, Real.exp (-(transportCLM (0, x) ^ 2)) :=
  vlasov_casimir_by_characteristics volume translationFlow transportCLM
    (fun _ => transportCLM) (fun _ _ => 1) translationFlow_zero translationFlow_preserving
    translationFlow_deriv (fun _ => transportCLM.hasFDerivAt) (fun _ _ => transportCLM_pde)
    (fun y => Real.exp (-(y ^ 2))) t

end Coelestis.Plasma
