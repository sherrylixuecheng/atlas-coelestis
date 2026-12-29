import CoelestisStatements.SoftMatter.FrankFrameBoundary
import Mathlib.Tactic

/-!
# PS-15 · Frank coercivity with zero net saddle-splay flux

For a unit director with tangent Cartesian derivative, the squared twist
is the square of the projection of the curl onto the director.
If the integral of the saddle-splay density vanishes, a common lower bound
on the three elastic constants gives the same lower bound on bulk energy
in terms of the integrated Frobenius square of the director gradient.
The integral theorem takes the zero-flux identity as an input. Periodic
box cancellation is available separately in FrankPeriodicBox.
-/

set_option autoImplicit false

open Matrix MeasureTheory

namespace Coelestis.SoftMatter

/-- Identify squared twist directly in the Cartesian frame. -/
theorem frank_twist_sq_cartesian (n : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hUnit : n ⬝ᵥ n = 1) (hTan : n ᵥ* A = 0) :
    frankTwistSq n A =
      (n 0 * (A 2 1 - A 1 2) + n 1 * (A 0 2 - A 2 0) +
        n 2 * (A 1 0 - A 0 1)) ^ 2 := by
  sorry

/-- Positive lower bounds on all three moduli yield a gradient energy bound at zero net flux. -/
theorem frank_bulk_coercivity_zero_flux {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (n : X → Fin 3 → ℝ) (A : X → Matrix (Fin 3) (Fin 3) ℝ)
    (hUnit : ∀ x, n x ⬝ᵥ n x = 1) (hTan : ∀ x, n x ᵥ* A x = 0)
    (K₁ K₂ K₃ k : ℝ) (h₁ : k ≤ K₁) (h₂ : k ≤ K₂) (h₃ : k ≤ K₃)
    (hGradInt : Integrable (fun x => ((A x)ᵀ * A x).trace) μ)
    (hSaddleInt : Integrable (fun x => frankSaddleDensity (A x)) μ)
    (hZero : (∫ x, frankSaddleDensity (A x) ∂μ) = 0)
    (hBulkInt : Integrable (fun x => K₁ * (A x).trace ^ 2 +
      K₂ * frankTwistSq (n x) (A x) + K₃ * frankBendSq (n x) (A x)) μ) :
    k * (∫ x, ((A x)ᵀ * A x).trace ∂μ) ≤
      ∫ x, K₁ * (A x).trace ^ 2 + K₂ * frankTwistSq (n x) (A x) +
        K₃ * frankBendSq (n x) (A x) ∂μ := by
  sorry

end Coelestis.SoftMatter
