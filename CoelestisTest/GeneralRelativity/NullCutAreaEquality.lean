import Coelestis.GeneralRelativity.NullCutAreaEquality

set_option autoImplicit false

open Coelestis.GeneralRelativity

open MeasureTheory

example : (fun _ : Unit => (0 : ℝ)) =ᵐ[Measure.dirac ()] 0 := by
  have h := null_cut_area_eq_iff_ae (Measure.dirac ()) (Measure.dirac ())
    (fun _ => (2 : ℝ)) (fun _ => (2 : ℝ)) (fun _ => 0)
    (integrable_const _) (integrable_const _) (integrable_const _)
    (Filter.Eventually.of_forall fun _ => le_rfl)
    (Filter.Eventually.of_forall fun _ => le_rfl)
  exact (h.mp (by simp)).2
