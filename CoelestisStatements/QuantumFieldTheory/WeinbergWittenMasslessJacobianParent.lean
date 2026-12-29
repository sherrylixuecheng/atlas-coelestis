import CoelestisStatements.QuantumFieldTheory.WeinbergWittenMasslessMeasureParent
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# QF-22 · Jacobian of the future massless spatial action

At a nonzero spatial momentum, the time component of the shell
differentiates as the radial covector. Multiplying the Lorentz matrix
by the corresponding time-row shear makes the spatial derivative its
principal minor. This minor is the time-time entry of the inverse
of the sheared determinant-one matrix and equals the ratio of
outgoing and incoming energies.
-/

set_option autoImplicit false

open Complex Matrix MatrixGroups MeasureTheory Set
open scoped BigOperators InnerProductSpace ENNReal

namespace Coelestis.QuantumFieldTheory

local notation "P" => (Fin 4 → ℂ)
local notation "Spin" => SL(2, ℂ)
local notation "V3" => EuclideanSpace ℝ (Fin 3)

/-- The determinant of the spatial derivative on the future null
shell equals the positive ratio of the outgoing and incoming energies. -/
theorem weinberg_witten_massless_spatial_jacobian
    (g : SL(2, ℂ)) (k : EuclideanSpace ℝ (Fin 3)) (hk : k ≠ 0) :
    ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasFDerivAt (weinbergWittenMasslessSpatialAction g) L k ∧
        L.det = ‖weinbergWittenMasslessSpatialAction g k‖ / ‖k‖ := by
  sorry

/-- The spectral measure d³k/(2|k|) is invariant under the actual
future massless action. The Jacobian theorem is used away from zero;
the chart origin is fixed and contributes no mass. -/
theorem weinberg_witten_massless_measure_preserved (g : SL(2, ℂ)) :
    MeasurePreserving (weinbergWittenMasslessSpatialAction g)
      weinbergWittenMasslessMeasure weinbergWittenMasslessMeasure := by
  sorry

end Coelestis.QuantumFieldTheory
