import CoelestisStatements.CondensedMatter.HaldaneExteriorBerryFlux

/-!
# CD-14 · Haldane north–south Berry connection difference

Use the occupied-projector convention of HaldaneExteriorBerryFlux. On the
overlap of the two charts, the south potential is the north potential on
the orientation-preservingly rotated texture `(X, -Y, -Z)`. The north
potential minus the south potential gives the differential of azimuth,
expressed globally on the overlap as a real differential form. The
radius cancels, so this form uses the original planar Bloch coefficients.
A winding computation and a punctured-domain Stokes argument are still
needed for the interior flux.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

/-- The Haldane chart connection difference equals the angular form of the
original planar Bloch vector wherever that vector is nonzero. -/
theorem haldane_chart_connection_difference (m c : ℝ) (k v : ℝ × ℝ)
    (hPlanar : haldaneAngleX k ≠ 0 ∨ haldaneAngleY k ≠ 0) :
    let X := fun p => haldaneAngleX p / haldaneAngleRadius m c p
    let Y := fun p => haldaneAngleY p / haldaneAngleRadius m c p
    let Z := fun p => haldaneAngleZ m c p / haldaneAngleRadius m c p
    haldaneChartPotential v X Y Z k -
        haldaneChartPotential v X (fun p => -Y p) (fun p => -Z p) k =
      (haldaneAngleX k * haldanePartial v haldaneAngleY k -
        haldaneAngleY k * haldanePartial v haldaneAngleX k) /
        (haldaneAngleX k ^ 2 + haldaneAngleY k ^ 2) := by
  sorry

end Coelestis.CondensedMatter
