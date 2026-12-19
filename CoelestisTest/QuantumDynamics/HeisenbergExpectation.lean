import Coelestis.QuantumDynamics.HeisenbergExpectation

open Coelestis.QuantumDynamics

open scoped InnerProductSpace

example : HasDerivAt (fun _ : ℝ => (⟪(1 : ℂ), (1 : ℂ)⟫_ℂ)) 0 0 := by
  have h := heisenberg_expectation_hasDerivAt (V := ℂ) 0
    (ContinuousLinearMap.id ℂ ℂ) (by intro x y; simp)
    (ψ := fun _ => 1) (t := 0) (by simpa using hasDerivAt_const (0 : ℝ) (1 : ℂ))
  simpa using h
