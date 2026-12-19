import Coelestis.SoftMatter.PhantomProjectedShear

/-! PS-12 · A one-strand mode of unit length and deterministic unit second moment. -/
open MeasureTheory
set_option autoImplicit false
namespace Coelestis.SoftMatter
example : (∫ ω, rubberMode (fun _ : Unit => 1) (fun _ _ : Unit => (1 : ℝ)) ω *
    rubberMode (fun _ : Unit => 1) (fun _ _ : Unit => (1 : ℝ)) ω ∂Measure.dirac ()) = 1 := by
  apply (rubber_mode_moment (Measure.dirac ()) (fun _ : Unit => 1) (by simp)
    (fun _ _ : Unit => (1 : ℝ)) (fun _ _ : Unit => (1 : ℝ)) 1
    (fun _ _ => integrable_const _) (fun e j => by cases e; cases j; simp)).2
end Coelestis.SoftMatter
