import Coelestis.QuantumDynamics.WKB

/-!
# Tests for QD-10 · WKB approximation and linear turning-point connection

The constant-barrier exponential checks the transport hypotheses and the
resulting zero residual. The dimensionless action is evaluated at zero and
one.
-/

namespace Coelestis.QuantumDynamics.WKBTest

open Filter
open scoped Topology

/-- For a unit barrier, unit scale, and constant amplitude, the exponential
mode is an exact solution. -/
example (x : ℝ) : deriv (deriv Real.exp) x = Real.exp x := by
  have hA : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun _ : ℝ => (1 : ℝ)) y :=
    Eventually.of_forall fun _ => differentiableAt_const _
  have hS : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun t : ℝ => t) y :=
    Eventually.of_forall fun _ => differentiableAt_id
  have hA' : DifferentiableAt ℝ (deriv (fun _ : ℝ => (1 : ℝ))) x := by
    simp
  have hS' : DifferentiableAt ℝ (deriv (fun t : ℝ => t)) x := by
    rw [deriv_id'']
    exact differentiableAt_const _
  have h := wkb_residual (A := fun _ => 1) (S := fun t => t) (x := x)
    (ε := 1) (κ := 1) one_ne_zero hA hS hA' hS' Real.hasDerivAt_exp
    (by simpa using Real.hasDerivAt_exp x) (by simp)
  have hExact : deriv (deriv Real.exp) x - Real.exp x = 0 := by
    simpa only [one_pow, one_mul, div_one, deriv_id'', deriv_const', zero_mul] using h
  exact sub_eq_zero.mp hExact

example : airyWkbAction 0 = 0 := by
  norm_num [airyWkbAction, Real.zero_rpow]

example : airyWkbAction 1 = 2 / 3 := by
  simp [airyWkbAction]

end Coelestis.QuantumDynamics.WKBTest
