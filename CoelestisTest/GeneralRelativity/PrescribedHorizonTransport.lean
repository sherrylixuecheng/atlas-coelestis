import Coelestis.GeneralRelativity.PrescribedHorizonTransport

set_option autoImplicit false
open MeasureTheory Filter
namespace Coelestis.GeneralRelativity

/- A nontrivial two-point transport instance. The old cohort gains one unit
of density and the joining cohort contributes one unit, so the inequality is
strict and the equality-rigidity branch is false. -/
example :
    (∫ _ : Bool, (1 : ℝ) ∂(Measure.count)) ≤
      (∫ _ : Bool, (2 : ℝ) ∂(Measure.count)) +
        (∫ _ : Unit, (1 : ℝ) ∂(Measure.dirac ())) := by
  have h := prescribed_horizon_transport_area
    (Measure.count : Measure Bool) (Measure.dirac : Measure Unit)
    (fun _ : Bool => (1 : ℝ)) (fun _ : Bool => 2) (fun _ : Unit => 1)
    (integrable_const (1 : ℝ)) (integrable_const (2 : ℝ))
    (integrable_const (1 : ℝ))
    (by filter_upwards with x; norm_num)
    (by filter_upwards with x; norm_num)
  exact h.1

example :
    ((∫ _ : Unit, (1 : ℝ) ∂(Measure.dirac ())) =
      (∫ _ : Unit, (1 : ℝ) ∂(Measure.dirac ())) +
        (∫ _ : Unit, (0 : ℝ) ∂(Measure.dirac ())) ↔
      (fun _ : Unit => (1 : ℝ)) =ᵐ[Measure.dirac ()] (fun _ => 1) ∧
        (fun _ : Unit => (0 : ℝ)) =ᵐ[Measure.dirac ()] 0) := by
  apply (prescribed_horizon_transport_area
    (Measure.dirac : Measure Unit) (Measure.dirac : Measure Unit)
    (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => 1) (fun _ : Unit => 0)
    (integrable_const (1 : ℝ)) (integrable_const (1 : ℝ))
    (integrable_const (0 : ℝ))
    (by filter_upwards with x; rfl)
    (by filter_upwards with x; norm_num)).2
  simp

end Coelestis.GeneralRelativity
