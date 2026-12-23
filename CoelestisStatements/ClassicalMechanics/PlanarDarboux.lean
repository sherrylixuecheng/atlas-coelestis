import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# CM-39 · Planar Darboux coordinates for a variable area form

For a smooth density `ρ` on the real plane and a point where `ρ ≠ 0`, the form
`ρ dy ∧ dx` has local canonical coordinates. Keep `q = x` and integrate `ρ`
in the second coordinate to obtain `p`. The fundamental theorem of calculus
gives the pullback identity, and the inverse function theorem gives a local
coordinate change. The density is globally smooth on the plane, but need
only be nonzero at the given point.

This is a two-dimensional coordinate result related to CM-25. The manifold
theorem in arbitrary even dimension requires additional arguments.
-/

namespace Coelestis.ClassicalMechanics

open Set MeasureTheory intervalIntegral
open scoped ContDiff


/-- The triangular coordinate change integrating the area density along vertical lines. -/
noncomputable def planarDarbouxCoordinates (ρ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1, ∫ t in 0..z.2, ρ (z.1, t))

/-- In the chart `(q, p)`, the pullback of `dp ∧ dq` is `ρ dy ∧ dx`. -/
theorem planar_darboux (ρ : ℝ × ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (a : ℝ × ℝ) (ha : ρ a ≠ 0) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      a ∈ e.source ∧ (e : (ℝ × ℝ) → ℝ × ℝ) = planarDarbouxCoordinates ρ ∧
      ContDiff ℝ ∞ (e : (ℝ × ℝ) → ℝ × ℝ) ∧
      ContDiffOn ℝ ∞ (e.symm : (ℝ × ℝ) → ℝ × ℝ) e.target ∧
      ∀ z v w : ℝ × ℝ,
        (fderiv ℝ e z v).2 * (fderiv ℝ e z w).1 -
          (fderiv ℝ e z v).1 * (fderiv ℝ e z w).2 =
        ρ z * (v.2 * w.1 - v.1 * w.2) := by
  sorry

end Coelestis.ClassicalMechanics
