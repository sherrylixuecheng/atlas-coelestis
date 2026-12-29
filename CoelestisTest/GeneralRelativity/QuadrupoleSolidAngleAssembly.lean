import Coelestis.GeneralRelativity.QuadrupoleSolidAngleAssembly
import Mathlib.Tactic

/-! # GR-09 · Known angular moments of the actual normalized sphere law -/

set_option autoImplicit false

open Coelestis.GeneralRelativity MeasureTheory

/-- The first Cartesian direction component has mean square one third
under the concrete normalized native solid-angle measure, and its mixed
second moment with the second component vanishes. -/
example : (∫ n, (n.1 0) ^ 2 ∂quadrupoleSolidAngleMeasure) = 1 / 3 ∧
    (∫ n, n.1 0 * n.1 1 ∂quadrupoleSolidAngleMeasure) = 0 := by
  let : IsProbabilityMeasure quadrupoleSolidAngleMeasure := quadrupole_solid_angle_probability
  constructor
  · simpa [pow_two, quadrupoleDelta] using quadrupoleIsotropic_second quadrupole_solid_angle_isotropic 0 0
  · simpa [quadrupoleDelta] using quadrupoleIsotropic_second quadrupole_solid_angle_isotropic 0 1
