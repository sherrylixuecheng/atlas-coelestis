import Coelestis.ExcitedStates.MeadTruhlar

/-! Known values and a smooth nuclear amplitude for the ES-11 circular model. -/

namespace Coelestis.ExcitedStates

open Complex

example : meadTruhlarState 0 = ![1, 0] := by
  norm_num [meadTruhlarState]

example : meadTruhlarState Real.pi = ![0, I] := by
  funext j
  fin_cases j <;> norm_num [meadTruhlarState, exp_pi_mul_I]

example :
    -meadTruhlarInner (meadTruhlarState 0)
      (fun j => deriv (deriv (fun s => (1 : ℂ) * meadTruhlarState s j)) 0) = 1 / 2 := by
  rw [meadTruhlar_projectedAngularKinetic (fun _ : ℝ => (1 : ℂ)) 0 contDiffAt_const]
  have h : meadTruhlarAngularDerivative (fun _ : ℝ => (1 : ℂ)) = fun _ => I / 2 := by
    funext s
    simp [meadTruhlarAngularDerivative]
  rw [h]
  simp only [meadTruhlarAngularDerivative, deriv_const, zero_add]
  linear_combination -I_sq / 4

end Coelestis.ExcitedStates
