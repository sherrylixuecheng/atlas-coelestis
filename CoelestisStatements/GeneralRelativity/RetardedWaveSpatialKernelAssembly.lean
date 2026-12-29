import PhyslibAlpha.ClassicalFieldTheory.KleinGordon.ClosedForm.MasslessSpace
import PhyslibAlpha.ClassicalFieldTheory.KleinGordon.GreenOperators

/-!
# GR-09 · Exterior spatial kernel of the real scalar retarded wave solution

For a real compact smooth source on Minkowski spacetime, suppose the source
vanishes off a common compact spatial set. At observations exterior to that
set, the actual vendor real retarded wave operator is the volume integral
of the source at the exact retarded times, divided by distance and by
`4π`. Time and Euclidean spatial distance use light speed one.

The proof turns the vendor spherical Duhamel formula into a spatial volume
integral by time reflection, polar coordinates and the unit-sphere surface
measure. The exterior assumption gives ordinary integrability without
encountering the observer pole. Extension to noncompact past-compact sources,
metric stress normalization, wave-zone replacement and flux are separate.
Catalogue id: GR-09.
-/

set_option autoImplicit false

open Minkowski MeasureTheory KleinGordon.Spacetime SpaceTime WaveEquation GreenOperator

namespace Coelestis.GeneralRelativity

/-- A compact real test source in the vendor time-space coordinates. -/
noncomputable def retardedWaveCoordinateSource (f : TestField 3 ℝ)
    (t : ℝ) (x : Space 3) : ℝ :=
  (f.val : SpaceTime 3 → ℝ) ((coordinates 3).symm (t, x))

/-- The Euclidean spatial kernel of the actual real retarded wave Green
operator for a compact smooth source, at an exterior observer. -/
theorem retarded_wave_spatial_kernel_exterior
    (f : TestField 3 ℝ) (K : Set (Space 3)) (hK : IsCompact K)
    (hSource : ∀ s y, y ∉ K → retardedWaveCoordinateSource f s y = 0)
    (t : ℝ) (x : Space 3) (hx : x ∉ K) :
    Integrable (fun y => retardedWaveCoordinateSource f (t - ‖y - x‖) y / ‖y - x‖) ∧
      ((realRetardedGreenOperator (d := 3) 0).toLinearMap f : SpaceTime 3 → ℝ)
        ((coordinates 3).symm (t, x)) =
        (1 / (4 * Real.pi)) *
          ∫ y in K, retardedWaveCoordinateSource f (t - ‖y - x‖) y / ‖y - x‖ := by
  sorry

end Coelestis.GeneralRelativity
