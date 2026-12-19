import Coelestis.Microstructure.FiniteStereology

open scoped BigOperators

namespace Coelestis.Microstructure.Test

-- A single occupied site in two equally weighted planes.
example :
    let point : Fin 2 × (Fin 1 × Fin 1) → ℝ := fun p => if p.1 = 0 then 1 else 0
    (∑ x : Fin 2, ∑ yz : Fin 1 × Fin 1, point (x, yz)) / 2 = 1 / 2 := by
  norm_num [Fin.sum_univ_two, Fintype.sum_prod_type]

example := voxel_stereology (X := Fin 2) (Y := Fin 1) (Z := Fin 1)
  (fun p => decide (p.1 = 0))

open MeasureTheory in
example : (∫ _ω : ℝ, ∫ _x : ℝ, (1:ℝ) ∂Measure.dirac 0 ∂Measure.dirac 0) = 1 := by
  exact stationary_stereology (Measure.dirac (0:ℝ)) (Measure.dirac (0:ℝ))
    (fun _ _ => 1) 1 measurable_const (by simp) (by simp)

end Coelestis.Microstructure.Test
