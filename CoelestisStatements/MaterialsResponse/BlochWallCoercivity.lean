import CoelestisStatements.MaterialsResponse.BlochWallSecondVariation
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# MR-22 · Whole-line Bloch-wall coercivity modulo translation

For the actual translated exchange–anisotropy wall, its linearized
first-order square controls the whole-line L² mass of compactly
supported C¹ variations orthogonal to the wall speed. The constant
is the anisotropy coefficient κ² for the square (twice this for the
second variation). Exact orthogonality produces a compactly supported
preimage under the adjoint first-order operator. Its partner square
has the constant positive potential κ².
-/

set_option autoImplicit false
open Filter Function MeasureTheory Set
open scoped Topology

namespace Coelestis.MaterialsResponse

/-- Exact residual above the compact Bloch-wall gap, witnessed by the adjoint preimage. -/
theorem blochWall_compact_adjoint_residual (θ η w : ℝ → ℝ) (α κ c : ℝ)
    (hα : 0 < α) (hκ : 0 < κ)
    (hθ : θ = fun x => 2 * Real.arctan (Real.exp (κ / α * (x - c))))
    (hη : ∀ x, HasDerivAt η (w x) x) (hw : Continuous w) (hηs : HasCompactSupport η)
    (hOrth : ∫ x, η x * deriv θ x = 0) :
    let A : ℝ → ℝ := fun x => α * w x - κ * Real.cos (θ x) * η x
    ∃ y z : ℝ → ℝ, HasCompactSupport y ∧ Continuous z ∧
      (∀ x, HasDerivAt y (z x) x) ∧
      (∫ x, A x ^ 2) - κ ^ 2 * (∫ x, η x ^ 2) =
        (∫ x, (A x - κ ^ 2 * y x) ^ 2) + α ^ 2 * κ ^ 2 * (∫ x, z x ^ 2) := by
  sorry

/-- The whole-line linearized Bloch-wall square controls orthogonal compact test variations. -/
theorem blochWall_coercive_orthogonal_compact (θ η w : ℝ → ℝ) (α κ c : ℝ)
    (hα : 0 < α) (hκ : 0 < κ)
    (hθ : θ = fun x => 2 * Real.arctan (Real.exp (κ / α * (x - c))))
    (hη : ∀ x, HasDerivAt η (w x) x) (hw : Continuous w) (hηs : HasCompactSupport η)
    (hOrth : ∫ x, η x * deriv θ x = 0) :
    κ ^ 2 * (∫ x, η x ^ 2) ≤ ∫ x, (α * w x - κ * Real.cos (θ x) * η x) ^ 2 := by
  sorry

end Coelestis.MaterialsResponse
