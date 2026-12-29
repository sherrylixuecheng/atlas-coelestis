import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim
import CoelestisStatements.ClassicalMechanics.Rutherford

/-!
# Rutherford cross section from the incoming beam area

A homogeneous incoming beam of unit flux density has transverse Lebesgue area as its
particle count per unit time. We assign to each impact point the Rutherford scattering angle
at its distance from the beam axis. For a measurable polar-angle set in `(0, π)`, the scattered
count is the incident area of its preimage. Polar coordinates yield the factor `2π b` in impact
radius, then the one-dimensional change of variables supplies the absolute derivative of
`b(θ)`. The resulting density against azimuth-integrated solid angle `2π sin θ dθ` is
`(k/(4E))² / sin⁴(θ/2)`.

The energy and repulsive coupling are positive. The orbit-to-angle law is the one obtained for
each supplied trajectory in CM-12; the construction of a full family of Newton trajectories
with prescribed incoming data is a separate question. Only azimuth-integrated counts are
considered. Catalogue parent: CM-12.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open MeasureTheory Real Set
open scoped ENNReal

/-- The outgoing polar angle assigned to a transverse impact point at positive radius. The value
at the origin is the head-on angle and does not affect any outgoing particle count. -/
noncomputable def rutherfordBeamAngle (k E : ℝ) (z : ℂ) : ℝ :=
  deflectionAngle (√(1 + (2 * E * ‖z‖ / k) ^ 2))

/-- Lebesgue area in a uniform incident beam, pushed forward to outgoing polar angles, has
Rutherford density against the azimuth-integrated solid angle on `(0, π)`. -/
theorem rutherford_beamAngle_map_apply (k E : ℝ) (hk : 0 < k) (hE : 0 < E)
    {s : Set ℝ} (hs : MeasurableSet s) (hAngle : s ⊆ Ioo 0 π) :
    Measure.map (rutherfordBeamAngle k E) (volume : Measure ℂ) s =
      ∫⁻ θ in s, ENNReal.ofReal ((k / (4 * E)) ^ 2 / sin (θ / 2) ^ 4) *
        ENNReal.ofReal (2 * π * sin θ) := by
  sorry

end Coelestis.ClassicalMechanics
