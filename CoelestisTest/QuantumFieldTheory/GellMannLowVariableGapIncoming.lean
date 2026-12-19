import Coelestis.QuantumFieldTheory.GellMannLowVariableGapIncoming

/-! QF-31 · A stationary projection in a two-band system. -/

open Filter Coelestis.QuantumFieldTheory
open scoped Topology

example : ∃ L : ℝ, Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 L) ∧ ‖L - 1‖ ≤ 0 := by
  simpa using gellMannLow_variableGap_incoming (B := ℝ)
    (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 2) (fun _ => 0) 1 1 1 0 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun t => hasDerivAt_const t (2 : ℝ)) continuous_const (by simp)
    (by simp) (by simp) (by simp)
    (fun t => hasDerivAt_const t (1 : ℝ)) (fun t => hasDerivAt_const t (0 : ℝ))
    continuous_const (by simp) (by simp) (by norm_num)
    (fun t _ => by simpa using hasDerivAt_const t (1 : ℝ))
    (fun t _ => by simpa using hasDerivAt_const t (1 : ℝ))
