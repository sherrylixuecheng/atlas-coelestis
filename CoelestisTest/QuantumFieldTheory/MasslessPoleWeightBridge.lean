import Coelestis.QuantumFieldTheory.MasslessPoleWeightBridge

open MeasureTheory
open scoped NNReal
set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory

example (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    (Measure.map (fun s : ℝ≥0 => (s : ℝ)) μ).real ({0} : Set ℝ) = μ.real ({0} : Set ℝ≥0) := by
  simp only [Measure.real]
  rw [Measure.map_apply (by fun_prop : Measurable (fun s : ℝ≥0 => (s : ℝ)))
    (measurableSet_singleton _)]
  have hpre : (fun s : ℝ≥0 => (s : ℝ)) ⁻¹' ({0} : Set ℝ) = ({0} : Set ℝ≥0) := by
    ext s
    simp
  rw [hpre]

end Coelestis.QuantumFieldTheory
