import CoelestisStatements.Elasticity.FlamantHalfPlane
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# EA-64 · Distributional boundary load of the native Flamant stress

For the half-plane with the second Cartesian coordinate increasing into
the solid, the native Flamant stress does work `P v_y(0,0)` against the
gradient of any compactly supported C¹ virtual displacement. The stress
work is absolutely integrable through the load. Under zero extension of
the stress, the distributional divergence is consequently
`−P e_y δ_(0,0)`; the outward traction on the boundary is the opposite
sign, since its unit normal is `−e_y`. The computation uses polar
coordinates and the actual radial derivatives of both test components.
-/

namespace Coelestis.Elasticity

open MeasureTheory Set

/-- Stress contracted with the Cartesian gradient of a virtual displacement,
using the actual native Flamant normal and shear stresses. -/
noncomputable def flamantStressWorkDensity (P : ℝ) (vx vy : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  flamantSigmaXX P p.1 p.2 * fderiv ℝ vx p (1, 0) +
    flamantSigmaXY P p.1 p.2 * fderiv ℝ vx p (0, 1) +
    (flamantSigmaXY P p.1 p.2 * fderiv ℝ vy p (1, 0) +
      flamantSigmaYY P p.1 p.2 * fderiv ℝ vy p (0, 1))

/-- The actual Flamant stress work is absolutely integrable over the solid and
its weak value is the action of the outward boundary force at the origin. -/
theorem flamant_half_plane_boundary_point_load (P : ℝ) (vx vy : ℝ × ℝ → ℝ)
    (hCx : ContDiff ℝ 1 vx) (hCy : ContDiff ℝ 1 vy)
    (hSx : HasCompactSupport vx) (hSy : HasCompactSupport vy) :
    IntegrableOn (flamantStressWorkDensity P vx vy)
        (univ ×ˢ Ioi (0 : ℝ)) volume ∧
      (∫ p in univ ×ˢ Ioi (0 : ℝ), flamantStressWorkDensity P vx vy p) = P * vy (0, 0) := by
  sorry

end Coelestis.Elasticity
