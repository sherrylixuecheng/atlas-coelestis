import Coelestis.Plasma.WoltjerHilbertRigidity

section

open scoped RealInnerProductSpace
namespace Coelestis.Plasma

example : ∃ v : ℝ, v ≠ 0 ∧ ContinuousLinearMap.id ℝ ℝ v = (1 : ℝ) • v := by
  apply woltjer_compact_top _ isCompactOperator_id (fun _ _ => rfl) zero_lt_one
  · intro x
    simp [real_inner_self_eq_norm_sq]
  · intro ε hε
    refine ⟨1, norm_one, ?_⟩
    simpa [real_inner_self_eq_norm_sq] using hε

example : ⟪ContinuousLinearMap.id ℝ ℝ 2, (2 : ℝ)⟫ = 4 := by
  norm_num [real_inner_self_eq_norm_sq]

end Coelestis.Plasma

end

open scoped RealInnerProductSpace

namespace Coelestis.Plasma

example : ⟪ContinuousLinearMap.id ℝ ℝ 3, (3 : ℝ)⟫ = (1 : ℝ) * ‖(3 : ℝ)‖ ^ 2 :=
  (woltjer_rayleigh_eq_iff (ContinuousLinearMap.id ℝ ℝ) (fun _ _ => rfl)
    1 (by intro z; simp [real_inner_self_eq_norm_sq]) 3).mpr (by simp)

example : ¬ ⟪(0 : ℝ →L[ℝ] ℝ) 1, (1 : ℝ)⟫ = (1 : ℝ) * ‖(1 : ℝ)‖ ^ 2 := by
  intro h
  have he := (woltjer_rayleigh_eq_iff (0 : ℝ →L[ℝ] ℝ) (by simp)
    1 (by intro z; simpa using sq_nonneg z) 1).mp h
  norm_num at he

end Coelestis.Plasma
