import Coelestis.SolidElectronic.WannierProjectedApproximation

open Coelestis.SolidElectronic

example :
    ∃ v : ℝ → ℝ, Continuous v ∧ (∀ x, ‖v x‖ = 1) ∧ ∀ x, v x = v x := by
  simpa using wannier_projected_approximation
    (fun _ : ℝ => ContinuousLinearMap.id ℝ ℝ) (fun _ => 1) (fun _ => (1 / 2 : ℝ))
    (by simp) (by simp) (by simp) (by simp) (by intro x; norm_num) (by fun_prop)
