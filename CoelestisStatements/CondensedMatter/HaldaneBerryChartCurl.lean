import CoelestisStatements.CondensedMatter.HaldaneOccupiedCurvature
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# CD-14 · Chart curl and cancellation of periodic Berry flux

For a unit Bloch vector and tangent derivatives, the occupied
projector curvature equals the curl formula of the chart potential
with denominator twice one plus the third component. For a globally
periodic potential, the torus integral of the curl is zero by Fubini
and the fundamental theorem of calculus. Applying the integral to
the Haldane exterior gauge requires checking its chart derivatives.
The interior region requires transition winding.
-/

set_option autoImplicit false
open MeasureTheory Set

namespace Coelestis.CondensedMatter

theorem haldane_berry_chart_curl (x y z ax ay az bx by' bz : ℝ)
    (hunit : x ^ 2 + y ^ 2 + z ^ 2 = 1) (hchart : 1 + z ≠ 0)
    (ha : x * ax + y * ay + z * az = 0) (hb : x * bx + y * by' + z * bz = 0) :
    haldaneOccupiedCurvature x y z ax ay az bx by' bz =
      ((ax * by' - ay * bx) / (1 + z) +
        ((x * ay - y * ax) * bz - (x * by' - y * bx) * az) /
          (2 * (1 + z) ^ 2) : ℝ) := by sorry

/-- Opposite edges of the fundamental rectangle cancel for a global potential. -/
theorem haldane_periodic_curl_integral (T : ℝ) (hT : 0 ≤ T)
    (A B D₁ D₂ : ℝ → ℝ → ℝ)
    (hA : ∀ x y, HasDerivAt (A x) (D₂ x y) y)
    (hB : ∀ x y, HasDerivAt (fun t => B t y) (D₁ x y) x)
    (hpA : ∀ x, A x T = A x 0) (hpB : ∀ y, B T y = B 0 y)
    (h₁ : Continuous (Function.uncurry D₁)) (h₂ : Continuous (Function.uncurry D₂)) :
    (∫ x in (0 : ℝ)..T, ∫ y in (0 : ℝ)..T, (D₁ x y - D₂ x y)) = 0 := by sorry

end Coelestis.CondensedMatter
