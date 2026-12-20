import Coelestis.Nonequilibrium.NetworkCurrentPoissonClock

open Coelestis.Nonequilibrium
open scoped NNReal

private noncomputable def fairKernel (_ _ : Bool) : ℝ := 1 / 2

private def fairIncrement (_ : Bool) (j : Bool) : ℝ := if j then 1 else -1

example (r : ℝ≥0) :
    HasSum (fun n : ℕ => (ProbabilityTheory.poissonMeasure r).real {n} *
      networkPathExpectation fairKernel (fun _ => 1 / 2) fairIncrement n
        (fun _ s => s ^ 2)) (r : ℝ) := by
  have h := (network_poisson_clock_corrected_moments fairKernel (fun _ => 1 / 2)
    fairIncrement (by intro i; norm_num [fairKernel, Fintype.sum_bool])
    (by intro j; norm_num [fairKernel, Fintype.sum_bool])
    (by intro i; norm_num [fairKernel, fairIncrement, Fintype.sum_bool]) r).2
  norm_num [fairKernel, fairIncrement, Fintype.sum_bool] at h
  convert h using 1

example :
    networkPathExpectation fairKernel (fun _ => 1 / 2) fairIncrement 1
      (fun _ s => s ^ 2) = 1 := by
  norm_num [networkPathExpectation, fairKernel, fairIncrement, Fintype.sum_bool]
