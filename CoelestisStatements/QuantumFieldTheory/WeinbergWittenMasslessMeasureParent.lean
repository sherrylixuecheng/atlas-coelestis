import CoelestisStatements.QuantumFieldTheory.WeinbergWittenMasslessOrbitParent
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# QF-22 · Local finiteness of the three-dimensional massless measure

The Cartesian spectral density is the reciprocal of twice the
spatial norm. Its singularity at the origin is locally integrable
in dimension three. Every nonempty open set has positive measure,
and the coordinate origin carries no atom.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal Topology

namespace Coelestis.QuantumFieldTheory

local notation "V3" => EuclideanSpace ℝ (Fin 3)

/-- The massless spectral density in spatial coordinates, with any
nonnegative value at the Lebesgue-null origin giving the same measure. -/
noncomputable def weinbergWittenMasslessDensity (k : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (2 * ‖k‖)⁻¹

/-- The three-dimensional massless spectral measure d³k/(2|k|). -/
noncomputable def weinbergWittenMasslessMeasure : Measure (EuclideanSpace ℝ (Fin 3)) :=
  volume.withDensity (fun k => ENNReal.ofReal (weinbergWittenMasslessDensity k))

/-- The massless spectral density defines a locally finite and
s-finite measure with full support and no mass at the origin. -/
theorem weinberg_witten_massless_measure_regular :
    IsLocallyFiniteMeasure weinbergWittenMasslessMeasure ∧
    SFinite weinbergWittenMasslessMeasure ∧
    weinbergWittenMasslessMeasure.IsOpenPosMeasure ∧
    weinbergWittenMasslessMeasure ({0} : Set (EuclideanSpace ℝ (Fin 3))) = 0 := by
  sorry

end Coelestis.QuantumFieldTheory
