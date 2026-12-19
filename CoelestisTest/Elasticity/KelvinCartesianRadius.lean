import Coelestis.Elasticity.KelvinCartesianRadius

/-! # Reciprocal radius and its longitudinal Hessian on a Cartesian axis. -/
set_option autoImplicit false
namespace Coelestis.Elasticity

example : kelvinInvRadius (![1, 0, 0] : Fin 3 → ℝ) = 1 := by
  norm_num [kelvinInvRadius, Fin.sum_univ_three]

example : HasDerivAt
    (fun t => deriv (fun s => kelvinInvRadius
      (kelvinTranslate (kelvinTranslate (![1, 0, 0] : Fin 3 → ℝ) 0 t) 0 s)) 0)
    2 0 := by
  have h := kelvin_invRadius_mixed_partial ![1, 0, 0] 0 0 (by norm_num [Fin.sum_univ_three])
  norm_num [kelvinInvRadius, Fin.sum_univ_three] at h ⊢
  exact h

end Coelestis.Elasticity
