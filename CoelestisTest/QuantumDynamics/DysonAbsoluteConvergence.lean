import Coelestis.QuantumDynamics.DysonAbsoluteConvergence

/-! Known-answer checks for `DysonAbsoluteConvergence`. -/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

open MeasureTheory Set

example : dysonOrderedTerm (fun _ : ℝ => (2 : ℝ)) 1 3 = 6 := by
  norm_num [dysonOrderedTerm]

example : Summable (fun n => ‖dysonOrderedTerm (fun _ : ℝ => (2 : ℝ)) n 3‖) := by
  apply summable_norm_dysonOrderedTerm _ continuous_const 3 2
  · norm_num
  · intro s hs
    norm_num
  · constructor <;> norm_num

end Coelestis.QuantumDynamics
