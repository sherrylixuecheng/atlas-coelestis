import Coelestis.QuantumFieldTheory.WardNormLimit

/-! QF-33 · A nonzero Ward contraction for two distinct external propagators. -/

set_option autoImplicit false

open Filter
open scoped Topology Ring

namespace Coelestis.QuantumFieldTheory

example : (ContinuousLinearMap.id ℝ ℝ) (-(1 / 2) : ℝ) =
    (↑((Units.mk0 (2 : ℝ) (by norm_num))⁻¹) : ℝ) - (↑((1 : ℝˣ)⁻¹) : ℝ) := by
  apply ward_norm_limit (l := (atTop : Filter ℕ)) (ContinuousLinearMap.id ℝ ℝ)
    (fun _ => 1) (fun _ => 2) (fun _ => -(1 / 2))
  · simpa using (tendsto_const_nhds (x := (1 : ℝ)))
  · simpa using (tendsto_const_nhds (x := (2 : ℝ)))
  · exact tendsto_const_nhds
  · filter_upwards with _
    norm_num [Ring.inverse_eq_inv]

end Coelestis.QuantumFieldTheory
