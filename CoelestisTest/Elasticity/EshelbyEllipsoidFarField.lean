import CoelestisStatements.Elasticity.EshelbyEllipsoidFarField

/-! An unequal-axis exterior cutoff and its normalized potential bounds. -/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.Elasticity

example :
    2 / Real.sqrt 17 ≤ eshelbyEllipsoidConfocalPotential ![1, 2, 3] ![2, 0, 0] ∧
      eshelbyEllipsoidConfocalPotential ![1, 2, 3] ![2, 0, 0] ≤ 2 / Real.sqrt 3 := by
  have ha : ∀ i : Fin 3, 0 < (![1, 2, 3] : Fin 3 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  have he : 1 < eshelbyConfocalLevel ![1, 2, 3] ![2, 0, 0] 0 := by
    norm_num [eshelbyConfocalLevel, Fin.sum_univ_three]
  have hr : eshelbyConfocalLevel ![1, 2, 3] ![2, 0, 0] 3 = 1 := by
    norm_num [eshelbyConfocalLevel, Fin.sum_univ_three]
  have ht := (eshelby_exterior_confocal_parameter_unique _ _ ha he).2.2 3 (by norm_num) hr
  have h := eshelby_exterior_confocal_far_bounds _ _ ha he
  dsimp only at h
  rw [← ht] at h
  norm_num [Fin.sum_univ_three, Fin.prod_univ_three] at h
  exact h

end Coelestis.Elasticity
