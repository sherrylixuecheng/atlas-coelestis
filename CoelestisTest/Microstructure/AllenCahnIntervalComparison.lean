import Coelestis.Microstructure.AllenCahnIntervalComparison

/-! # Constant negative difference on a unit cylinder. -/
set_option autoImplicit false
namespace Coelestis.Microstructure

open Set

example : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, (-1 : ℝ) ≤ 0 := by
  apply allenCahn_interval_comparison (fun _ => -1) 1 0 1 1 0
    (by norm_num) (by norm_num) (by norm_num) continuous_const
  · intro x
    exact differentiable_const _
  · intro t
    exact differentiable_const _
  · intro t
    simpa only [show deriv (fun _ : ℝ => (-1 : ℝ)) = fun _ => 0 from
      funext fun y => deriv_const y (-1 : ℝ)] using
      (differentiable_const (0 : ℝ) : Differentiable ℝ (fun _ : ℝ => (0 : ℝ)))
  · intros
    norm_num
  · intros
    norm_num
  · intro t ht x hx h
    norm_num at h

end Coelestis.Microstructure
