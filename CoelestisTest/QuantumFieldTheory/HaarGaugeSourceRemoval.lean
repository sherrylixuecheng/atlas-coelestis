import Coelestis.QuantumFieldTheory.HaarGaugeSourceRemoval

open Set Filter Topology
open MeasureTheory
namespace Coelestis.QuantumFieldTheory

example : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) :=
  haar_gauge_source_limit _ (fun _ => 0) 2 tendsto_const_nhds (by simp)

example (a : ℝ) : (Real.exp (0 : ℝ) - 1) * |a| = 0 := by simp

end Coelestis.QuantumFieldTheory
