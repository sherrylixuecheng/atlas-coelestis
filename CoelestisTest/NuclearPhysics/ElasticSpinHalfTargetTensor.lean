import Coelestis.NuclearPhysics.ElasticSpinHalfTargetTensor

/-!
# NP-21 · Breit-frame check of the physical spin-half target tensor

For mass one, the momenta `(5/4,0,0,±3/4)` are future-directed and on shell
with spacelike transfer. For `F₁ = 1` and `F₂ = 2`, the electric Sachs factor is
`-1/8` and the spin-averaged temporal charge tensor is `1/16`.
-/

set_option autoImplicit false

open Coelestis.NuclearPhysics
open scoped Lorentz.Vector

example :
    let p := labFourVector (5 / 4) 0 0 (-3 / 4)
    let p' := labFourVector (5 / 4) 0 0 (3 / 4)
    let X := labFourVector 1 0 0 0
    elasticTargetSpinAverage 1 1 2 p p' X X (elasticMassiveSpinors 1 p)
      (elasticMassiveSpinors 1 p') = 1 / 16 := by
  intro p p' X
  have hp : ⟪p, p⟫ₘ = (1 : ℝ) ^ 2 := by
    dsimp only [p]
    rw [lab_four_vector_minkowski]
    norm_num
  have hp' : ⟪p', p'⟫ₘ = (1 : ℝ) ^ 2 := by
    dsimp only [p']
    rw [lab_four_vector_minkowski]
    norm_num
  have hQ : ⟪p' - p, p' - p⟫ₘ ≤ 0 := by
    simp only [p, p', map_sub, ContinuousLinearMap.sub_apply, lab_four_vector_minkowski]
    norm_num
  have hU := elastic_massive_spinors_complete 1 p (by norm_num)
    (show (0 : ℝ) < 5 / 4 by norm_num) hp
  have hV := elastic_massive_spinors_complete 1 p' (by norm_num)
    (show (0 : ℝ) < 5 / 4 by norm_num) hp'
  rw [elastic_target_spin_average_eq_sachs 1 1 2 p p' X X _ _ (by norm_num) hp hp' hQ hU hV]
  dsimp only [p, p', X]
  simp only [map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    lab_four_vector_minkowski]
  norm_num
