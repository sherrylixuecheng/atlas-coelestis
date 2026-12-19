import Coelestis.Microstructure.AllenCahnMovingCubic

namespace Coelestis.Microstructure

open Set

example :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc t (t + 1),
      (fun _ : ℝ × ℝ => (-1 : ℝ)) (t, x) ≤ (fun _ : ℝ × ℝ => (0 : ℝ)) (t, x) := by
  apply allenCahn_moving_cubic_comparison
    (fun _ => -1) (fun _ => 0) (fun _ => 1) (fun p => 1 / p.2)
    (fun t => t) (fun t => t + 1) 1 1
  all_goals try fun_prop
  all_goals intros
  all_goals norm_num [deriv_const']
  all_goals linarith

end Coelestis.Microstructure
