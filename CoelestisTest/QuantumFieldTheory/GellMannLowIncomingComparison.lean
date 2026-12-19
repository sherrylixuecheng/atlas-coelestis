import Coelestis.QuantumFieldTheory.GellMannLowIncomingComparison

/-! QF-31 · The stationary identity evolution has zero incoming comparison error. -/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.QuantumFieldTheory

example : ∃ L : ℝ, Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 L) ∧ ‖L - 1‖ ≤ 0 := by
  let U : ℝ → ℝ := fun _ => 1
  let V : ℝ → ℝ := fun _ => 0
  have hU (t : ℝ) (_ : t ∈ Ici (0 : ℝ)) : HasDerivAt U ((1⁻¹ : ℝ) • V t * U t) t := by
    simpa [U, V] using hasDerivAt_const t (1 : ℝ)
  have hY (t : ℝ) (_ : t ∈ Ici (0 : ℝ)) :
      HasDerivAt U (-(U t * ((1⁻¹ : ℝ) • V t + V t))) t := by
    simpa [U, V] using hasDerivAt_const t (1 : ℝ)
  have hX (t : ℝ) (_ : t ∈ Ici (0 : ℝ)) : HasDerivAt V (V t) t := hasDerivAt_const t 0
  have h := gellMannLow_incoming_comparison U U V V V V 1 (by norm_num)
    hU hY hX (by simp [V]) (by simp [U]) (by simp [U, V])
    (by simpa [U, V] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0)))
  simpa [U, V] using h

end Coelestis.QuantumFieldTheory
