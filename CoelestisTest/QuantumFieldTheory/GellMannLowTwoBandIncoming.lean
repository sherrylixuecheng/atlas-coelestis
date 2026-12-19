import Coelestis.QuantumFieldTheory.GellMannLowTwoBandIncoming

/-! QF-31 · A constant path in the lower band satisfies the incoming estimates. -/

open Filter Coelestis.QuantumFieldTheory
open scoped Topology

example : ∃ L : ℝ, Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 L) ∧ ‖L - 1‖ ≤ 0 := by
  simpa using gellMannLow_twoBand_incoming (B := ℝ)
    (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0)
    0 2 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp) (by simp) (by simp)
    (fun t => hasDerivAt_const t (1 : ℝ)) (fun t => hasDerivAt_const t (0 : ℝ))
    continuous_const (by simp) (by simp) (by norm_num)
    (fun t _ => by simpa using hasDerivAt_const t (1 : ℝ))
    (fun t _ => by simpa using hasDerivAt_const t (1 : ℝ))
