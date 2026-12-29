import CoelestisStatements.Plasma.GradShafranovCriticalLimit
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# PL-110 · Regular points approaching a nonflat Grad–Shafranov critical point

At a meridional critical point, a nonzero second derivative in one
direction makes the first directional derivative nonzero along that
direction sufficiently close to, and away from, the point. At positive
radius the meridional path lifts into Cartesian space at fixed azimuth.
If the nearby regular points obey the actual Cartesian force balance,
their accumulation gives the scalar residual at the critical point
by the PL-88 limit theorem.

The direction hypothesis applies to nondegenerate meridional O and X
points and does not require a classification of the level sets. This
treats positive radius and prescribed C¹ profiles. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Set Filter
open scoped Topology

namespace Coelestis.Plasma

/-- A nonzero second directional derivative produces regular nearby points
along the punctured meridional line through a critical point. -/
theorem gradShafranov_eventually_regular_direction
    (ψ : ℝ × ℝ → ℝ) (q v : ℝ × ℝ) (hψ : ContDiff ℝ 2 ψ)
    (hCritical : fderiv ℝ ψ q = 0)
    (hSecond : (fderiv ℝ (fderiv ℝ ψ) q v) v ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝[≠] (0 : ℝ),
      fluxDerivR ψ (q + s • v) ≠ 0 ∨ fluxDerivZ ψ (q + s • v) ≠ 0 := by
  sorry

/-- The scalar equation holds at a positive-radius critical point with a
nonzero second directional derivative and locally balanced regular points. -/
theorem gradShafranov_of_nonzero_second_direction
    (ψ : ℝ × ℝ → ℝ) (F p : ℝ → ℝ) (μ : ℝ) (x : Fin 3 → ℝ) (v : ℝ × ℝ)
    (hψ : ContDiff ℝ 2 ψ) (hF : ContDiff ℝ 1 F) (hp : ContDiff ℝ 1 p) (hμ : 0 < μ)
    (hR : 0 < cylRadius x)
    (hCritical : fderiv ℝ ψ (cylRadius x, x 2) = 0)
    (hSecond : (fderiv ℝ (fderiv ℝ ψ) (cylRadius x, x 2) v) v ≠ 0)
    (hBalance : ∀ᶠ y in 𝓝 x,
      (fluxDerivR ψ (cylRadius y, y 2) ≠ 0 ∨ fluxDerivZ ψ (cylRadius y, y 2) ≠ 0) →
      ∀ i, crossProduct (μ⁻¹ • partialCurl3 (axisymField ψ F) y) (axisymField ψ F y) i =
        partialDeriv3 (fun z => p (ψ (cylRadius z, z 2))) y i) :
    gradShafranovResidual ψ F p μ (cylRadius x, x 2) = 0 := by
  sorry

end Coelestis.Plasma
