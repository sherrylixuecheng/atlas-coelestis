import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Goldstone Hessian zero mode (QF-123)

For a differentiable real potential on a finite-dimensional real field space, a
path of surjective linear symmetries takes a stationary configuration to
stationary configurations. The Hessian annihilates the tangent to the orbit.
When this tangent is nonzero, it is a zero mode of the quadratic potential.
The relativistic quantum spectrum and spontaneous breaking in the infinite-volume
theory are outside this statement.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

/-- A nonzero tangent to a symmetry orbit through a stationary point lies in the
kernel of the Hessian. -/
theorem goldstone_hessian_zero_mode
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (V : E → ℝ) (S : ℝ → E →L[ℝ] E) (vacuum tangent : E)
    (hDiff : Differentiable ℝ V)
    (hHess : DifferentiableAt ℝ (fderiv ℝ V) vacuum)
    (hStationary : fderiv ℝ V vacuum = 0)
    (hSurj : ∀ t, Function.Surjective (S t))
    (hInv : ∀ t x, V (S t x) = V x)
    (hBase : S 0 vacuum = vacuum)
    (hOrbit : HasDerivAt (fun t => S t vacuum) tangent 0)
    (hBroken : tangent ≠ 0) :
    tangent ≠ 0 ∧ fderiv ℝ (fderiv ℝ V) vacuum tangent = 0 := by
  sorry

end Coelestis.QuantumFieldTheory
