import Coelestis.DefectsDiffusion.EinsteinConstantPotential

/-!
# Tests for PS-05 · Force-free potentials

1. Nonvacuity: in the linear potential zero flux still forces `D = B k T`.
2. Counterexample instance: `D = 2`, `B k T = 1`.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.DefectsDiffusion.Test

/-- Test 1: with a force present the second alternative is impossible. -/
example (D : ℝ) (h : ∀ x, particleFlux D 1 1 (boltzmannProfile 1 1 1 1 (fun y => y))
    (fun y => y) x = 0) : D = 1 := by
  have hId : Differentiable ℝ (fun y : ℝ => y) := differentiable_id
  rcases (zeroFlux_iff_einstein_or_forceFree one_pos one_pos one_pos one_ne_zero hId).mp h
    with hD | hForce
  · linarith
  · have hOne : deriv (fun y : ℝ => y) 0 = 1 := (hasDerivAt_id' (0 : ℝ)).deriv
    have hZero := hForce 0
    rw [hOne] at hZero
    exact absurd hZero one_ne_zero

/-- Test 2: the counterexample at a point. -/
example : particleFlux 2 1 1 (boltzmannProfile 1 1 1 1 (fun _ => 0)) (fun _ => 0) 5 = 0 :=
  zeroFlux_constantPotential_not_einstein.1 5

end Coelestis.DefectsDiffusion.Test
