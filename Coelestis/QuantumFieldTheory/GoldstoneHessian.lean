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
  have hAlongOrbit (t : ℝ) : fderiv ℝ V (S t vacuum) = 0 := by
    have hComp := ((hDiff (S t vacuum)).hasFDerivAt).comp_continuousLinearMap vacuum
      (f := S t)
    have hInvariantFunction : (fun x => V (S t x)) = V :=
      funext (hInv t)
    have hDerivative : (fderiv ℝ V (S t vacuum)).comp (S t) = 0 := by
      simpa only [Function.comp_def, hInvariantFunction, hStationary] using
        hComp.fderiv.symm
    ext v
    obtain ⟨u, rfl⟩ := hSurj t v
    exact DFunLike.congr_fun hDerivative u
  have hAlong : HasDerivAt (fun t => fderiv ℝ V (S t vacuum))
      (fderiv ℝ (fderiv ℝ V) vacuum tangent) 0 :=
    hHess.hasFDerivAt.comp_hasDerivAt_of_eq 0 hOrbit hBase.symm
  have hConstant : (fun t => fderiv ℝ V (S t vacuum)) = fun _ => 0 :=
    funext hAlongOrbit
  rw [hConstant] at hAlong
  exact ⟨hBroken, hAlong.unique (hasDerivAt_const 0 0)⟩

end Coelestis.QuantumFieldTheory
