import Coelestis.QuantumFieldTheory.WilsonElitzurUniform

/-! # QF-29 · Zero source and the zero-coupling normalization -/

open MeasureTheory YangMills
namespace Coelestis.QuantumFieldTheory

variable {g : GaugeGroup} {l : ℕ+}

example (ν : Measure g.image) [IsProbabilityMeasure ν] (S : Configuration g l → ℝ) :
    wilsonSourcedExpectation ν 0 0 S (fun _ => 1) = 1 := by
  simp [wilsonSourcedExpectation]

example (v : Site l) (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (β : ℝ) :
    wilsonSourcedExpectation ν β 0 (fun _ : Configuration g l => 1) (fun _ => 0) = 0 := by
  have h := wilson_elitzur_uniform_bound v ν β 0
    (fun _ : Configuration g l => 1) (fun _ => 0) 1 0
    continuous_const continuous_const zero_le_one
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by simp)
  exact abs_eq_zero.mp (le_antisymm (by simpa using h) (abs_nonneg _))

end Coelestis.QuantumFieldTheory
