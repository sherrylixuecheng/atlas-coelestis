import Coelestis.Elasticity.KelvinExactTraction

set_option autoImplicit false

namespace Coelestis.Elasticity

private def axis (i : Fin 3) :
    {n : Fin 3 → ℝ // ∑ k, n k ^ 2 = 1} :=
  ⟨fun k => if k = i then 1 else 0, by fin_cases i <;> norm_num [Fin.sum_univ_three]⟩

private noncomputable def axisMean :
    ({n : Fin 3 → ℝ // ∑ k, n k ^ 2 = 1} → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (f (axis 0) + f (axis 1) + f (axis 2)) / 3
  map_add' f g := by simp only [Pi.add_apply]; ring
  map_smul' c f := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

-- Each Cartesian normal gives one component of the second moment.
example (F : Fin 3 → ℝ) (i : Fin 3) :
    4 * Real.pi * (1 : ℝ) ^ 2 *
      axisMean (fun n => kelvinSphereTraction 1 0 0 1 F n.val i) = -F i := by
  apply kelvin_sphere_actual_resultant 1 0 0 1 F (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) axisMean
  · norm_num [axisMean]
  · intro j
    fin_cases j <;> norm_num [axisMean, axis, dotProduct, Fin.sum_univ_three]

-- In the axial direction, ν = 0 gives the signed traction -1/(2π).
example : kelvinSphereTraction 1 0 0 1 (axis 0).val (axis 0).val 0 =
    -1 / (2 * Real.pi) := by
  rw [kelvin_sphere_traction_formula 1 0 0 1 _ _
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (axis 0).property]
  norm_num [axis, dotProduct, Fin.sum_univ_three] <;>
    field_simp [Real.pi_ne_zero] <;> ring

end Coelestis.Elasticity
