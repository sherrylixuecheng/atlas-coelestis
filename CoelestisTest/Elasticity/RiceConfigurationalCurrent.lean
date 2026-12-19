import Coelestis.Elasticity.RiceConfigurationalCurrent

set_option autoImplicit false

namespace Coelestis.Elasticity

example : riceCurrent 5 (fun _ j => if j = 0 then 2 else 0) (fun _ => 1) 0 = 1 := by
  norm_num [riceCurrent, Fin.sum_univ_two]

example :
    ∃ qx qy : ℝ, qx + qy = 0 ∧
      HasDerivAt (fun _ : ℝ => riceCurrent 5 (fun _ j => if j = 0 then 2 else 0)
        (fun _ => 1) 0) qx 0 ∧
      HasDerivAt (fun _ : ℝ => riceCurrent 5 (fun _ j => if j = 0 then 2 else 0)
        (fun _ => 1) 1) qy 0 := by
  apply rice_current_divergence_zero (Wx := 0) (ds := fun _ _ => 0) (dux := fun _ _ => 0)
    (W := fun _ _ => 5) (stress := fun _ j _ => if j = 0 then 2 else 0) (ux := fun _ _ _ => 1)
  · exact hasDerivAt_const 0 5
  · intro i j
    exact hasDerivAt_const 0 _
  · intro i j
    exact hasDerivAt_const 0 1
  · intros
    rfl
  · intro i
    norm_num
  · simp

end Coelestis.Elasticity
