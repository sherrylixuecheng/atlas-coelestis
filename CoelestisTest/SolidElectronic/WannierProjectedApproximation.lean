import Coelestis.SolidElectronic.WannierProjectedApproximation

open Coelestis.SolidElectronic

example :
    ∃ v : ℝ → ℝ, Continuous v ∧ (∀ x, ‖v x‖ = 1) ∧ ∀ x, v x = v x := by
  simpa using wannier_projected_approximation
    (fun _ : ℝ => ContinuousLinearMap.id ℝ ℝ) (fun _ => 1) (fun _ => (1 / 2 : ℝ))
    (by simp) (by simp) (by simp) (by simp) (by intro x; norm_num) (by fun_prop)

/-- A rank-one projector on the sup-normed plane `ℝ × ℝ` (onto the first axis), the frame
`u ≡ (1, 0)` and a non-constant trial section `a x = (1 + sin x / 4, sin x / 2)` within
distance `1/2` of the frame: the theorem yields a continuous unit section in the range. -/
example : ∃ v : ℝ → ℝ × ℝ, Continuous v ∧ (∀ x, ‖v x‖ = 1) ∧
    ∀ x, ((ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (v x) = v x := by
  apply wannier_projected_approximation
    (fun _ : ℝ => (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
    (fun _ => ((1 : ℝ), (0 : ℝ))) (fun x => (1 + Real.sin x / 4, Real.sin x / 2))
  · intro x
    simp [Prod.norm_def]
  · intro x
    simp
  · intro x v
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.inl_apply, Prod.norm_def, norm_zero]
    exact max_le_max le_rfl (norm_nonneg _)
  · intro x
    simp
  · intro x
    have hs := Real.abs_sin_le_one x
    simp only [Prod.mk_sub_mk, add_sub_cancel_left, sub_zero, Prod.norm_def,
      Real.norm_eq_abs, abs_div]
    rw [max_lt_iff]
    constructor <;> norm_num <;> linarith
  · fun_prop
