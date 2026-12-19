import Coelestis.QuantumFieldTheory.ScalarBubbleInvariantDiscontinuity

set_option autoImplicit false
open Complex Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

example :
    Tendsto (fun n => scalarBubbleAnalytic 1 ⟨5, scalarBubbleRegulator n⟩ -
      scalarBubbleAnalytic 1 ⟨5, -scalarBubbleRegulator n⟩)
      atTop (𝓝 (((2 * Real.pi * Real.sqrt (1 - 4 * (1 : ℝ) ^ 2 / 5) : ℝ) : ℂ) * I)) :=
  scalar_bubble_external_invariant_cut 1 5 (by norm_num) (by norm_num) scalarBubbleRegulator
    (fun _ => by unfold scalarBubbleRegulator; positivity) tendsto_one_div_add_atTop_nhds_zero_nat

end Coelestis.QuantumFieldTheory
