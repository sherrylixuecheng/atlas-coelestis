import Coelestis.ContinuumMechanics.UnsteadyBernoulli

/-!
# Tests for the unsteady Bernoulli laws (FL-01)

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics.Test

open Set
open scoped RealInnerProductSpace

/-- Fluid at rest under gravity on a line: `p = -g x`, `Φ = g x`, unit density. Every hypothesis
of the potential-flow law holds and gives the hydrostatic balance. -/
example (g x y : ℝ) : -(g * x) + g * x = -(g * y) + g * y := by
  have hLinear (c z : ℝ) : HasFDerivAt (fun z : ℝ => c * z) (innerSL ℝ c) z := by
    have h := ((hasDerivAt_id' z).const_mul c).hasFDerivAt
    refine h.congr_fderiv ?_
    ext
    simp
  have h := unsteady_bernoulli_irrotational (Ω := univ) isOpen_univ isPreconnected_univ
    (fun _ : ℝ => (0 : ℝ)) (fun _ => 0) (fun _ => -g) (fun _ => g) (fun _ => 0) (fun _ => 0)
    (fun z => -g * z) (fun z => g * z) (fun _ => 1) (fun q => q)
    (fun z _ => hasFDerivAt_const 0 z) (fun z _ => by simpa using hasFDerivAt_const (0 : ℝ) z)
    (fun z _ => hLinear (-g) z) (fun z _ => hLinear g z)
    (fun z _ => by simpa using hasDerivAt_id' (-g * z)) (fun _ _ _ _ => by simp)
    (fun _ _ => by simp) (mem_univ x) (mem_univ y)
  simpa using h

end Coelestis.ContinuumMechanics.Test
