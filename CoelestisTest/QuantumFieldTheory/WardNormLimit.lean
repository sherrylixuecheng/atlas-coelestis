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

/-- Non-constant propagators `K₁ n = 2 + 1/(n+1) → 2`, `K₂ n = 4`, with vertex
`Γ n = 1/4 - 1/K₁ n`: the theorem pins every limit of `Γ` to `1/4 - 1/2 = -1/4`. -/
example (γ : ℝ)
    (hΓ : Tendsto (fun n : ℕ => (1 / 4 : ℝ) - (2 + 1 / ((n : ℝ) + 1))⁻¹) atTop (𝓝 γ)) :
    γ = -(1 / 4) := by
  have h₁ : Tendsto (fun n : ℕ => (2 : ℝ) + 1 / ((n : ℝ) + 1)) atTop
      (𝓝 ((Units.mk0 (2 : ℝ) (by norm_num) : ℝˣ) : ℝ)) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (2 : ℝ)
  have h₂ : Tendsto (fun _ : ℕ => (4 : ℝ)) atTop
      (𝓝 ((Units.mk0 (4 : ℝ) (by norm_num) : ℝˣ) : ℝ)) := by
    simpa using tendsto_const_nhds (x := (4 : ℝ))
  have h := ward_norm_limit (ContinuousLinearMap.id ℝ ℝ) _ _ _ _ _ γ h₁ h₂ hΓ
    (Eventually.of_forall fun n => by simp [Ring.inverse_eq_inv])
  simp at h
  rw [h]
  norm_num

end Coelestis.QuantumFieldTheory
