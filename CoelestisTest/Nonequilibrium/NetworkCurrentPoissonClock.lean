import Coelestis.Nonequilibrium.NetworkCurrentPoissonClock

/-!
# Checks of the Poisson-clock corrected current moments (NE-55)

Non-vacuity: the fair two-state kernel `P i j = 1/2` with uniform stationary law and
increments `±1` is row-stochastic, stationary and centred, so the theorem applies.
Known answers: one step has second moment `1`; under a Poisson clock of mean `3`
the first moment is `0` and the second moment is `3 · 1 = 3`.
-/

set_option autoImplicit false

open Coelestis.Nonequilibrium
open scoped NNReal

private noncomputable def fairKernel (_ _ : Bool) : ℝ := 1 / 2

private def fairIncrement (_ : Bool) (j : Bool) : ℝ := if j then 1 else -1

private theorem fair_moments (r : ℝ≥0) :
    HasSum (fun n : ℕ => (ProbabilityTheory.poissonMeasure r).real {n} *
      networkPathExpectation fairKernel (fun _ => 1 / 2) fairIncrement n (fun _ s => s)) 0 ∧
    HasSum (fun n : ℕ => (ProbabilityTheory.poissonMeasure r).real {n} *
      networkPathExpectation fairKernel (fun _ => 1 / 2) fairIncrement n
        (fun _ s => s ^ 2)) (r : ℝ) := by
  have h := network_poisson_clock_corrected_moments fairKernel (fun _ => 1 / 2)
    fairIncrement (by intro i; norm_num [fairKernel, Fintype.sum_bool])
    (by intro j; norm_num [fairKernel, Fintype.sum_bool])
    (by intro i; norm_num [fairKernel, fairIncrement, Fintype.sum_bool]) r
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  norm_num [fairKernel, fairIncrement, Fintype.sum_bool] at h2
  convert h2 using 1

/-- Known answer at clock mean `3`: centred first moment, second moment `3`. -/
example :
    HasSum (fun n : ℕ => (ProbabilityTheory.poissonMeasure 3).real {n} *
      networkPathExpectation fairKernel (fun _ => 1 / 2) fairIncrement n (fun _ s => s)) 0 ∧
    HasSum (fun n : ℕ => (ProbabilityTheory.poissonMeasure 3).real {n} *
      networkPathExpectation fairKernel (fun _ => 1 / 2) fairIncrement n
        (fun _ s => s ^ 2)) ((3 : ℝ≥0) : ℝ) :=
  fair_moments 3

/-- Known answer: one step of the fair walk has second moment `1`. -/
example :
    networkPathExpectation fairKernel (fun _ => 1 / 2) fairIncrement 1
      (fun _ s => s ^ 2) = 1 := by
  norm_num [networkPathExpectation, fairKernel, fairIncrement, Fintype.sum_bool]
