import LiebThirring.Electrostatics.SlicingDivergence
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

/-!
# EL-18 · Compact exterior divergence in Euclidean three-space

For a compactly supported C¹ vector field outside a sphere of positive
radius, the integral of its divergence is the inward-oriented flux. An
ambient cutoff, native polar disintegration, and dominated convergence
give the sphere area factor and the boundary term.
-/

set_option autoImplicit false

open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology InnerProductSpace

namespace Coelestis.Electromagnetism

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S" => Metric.sphere (0 : E) 1

/-- Exterior divergence for a C¹ compactly supported vector field. The area
factor is native Euclidean `R² d(volume.toSphere)` in the physical chart.
The minus sign points into the excised ball. -/
theorem compact_exterior_divergence (c : E) {R : ℝ} (hR : 0 < R) (J : E → E)
    (hJ : ContDiff ℝ 1 J) (hJc : HasCompactSupport J) :
    (∫ x in {x : E | R < dist x c}, LiebThirring.positionDivergence J x) =
      -(∫ n : S, R ^ 2 * ⟪J (c + R • n.val), n.val⟫_ℝ
        ∂(volume : Measure E).toSphere) := by
  sorry

end Coelestis.Electromagnetism
