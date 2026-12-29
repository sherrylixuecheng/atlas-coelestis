import Coelestis.ContinuumMechanics.RayleighBenardProductTorus

/-! The kinetic-normalization multipliers give the known unit-torus diagonal mode. -/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

example : (rayleighLayerVelocity Real.pi (fun _ => 1)).1 =
    -(Real.pi / Real.sqrt (2 * Real.pi ^ 2)) := by
  unfold rayleighLayerVelocity rayleighLayerHorizontal rayleighLayerVertical
  simp only [Int.cast_one, mul_one, abs_of_pos Real.pi_pos, div_self Real.pi_ne_zero, neg_div]
  rw [show Real.pi ^ 2 + Real.pi ^ 2 = 2 * Real.pi ^ 2 by ring]

end Coelestis.ContinuumMechanics
