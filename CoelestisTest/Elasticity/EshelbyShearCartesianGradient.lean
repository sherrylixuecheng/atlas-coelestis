import Coelestis.Elasticity.EshelbyShearCartesianGradient

/-! Tests for the Cartesian shear gradient at a spherical Eshelby interface
(EA-14 supplement). -/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.Elasticity.EshelbyShearCartesianGradientTest

open Coelestis.Elasticity

/-- A symmetric, trace-free simple shear `E₀₁ = E₁₀ = 1`. -/
def E : Fin 3 → Fin 3 → ℝ := ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]]

/-- A unit point off the coordinate axes, `x = (3/5, 4/5, 0)`. -/
noncomputable def x : Fin 3 → ℝ := ![3 / 5, 4 / 5, 0]

lemma E_symm : ∀ i j, E i j = E j i := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

lemma E_trace : ∑ j, E j j = 0 := by
  simp [E, Fin.sum_univ_three]

/-- Known answer: `x` lies on the unit sphere. -/
lemma x_radius : eshelbyShearRadiusSq x = 1 := by
  norm_num [eshelbyShearRadiusSq, x, Fin.sum_univ_three]

/-- Known answer: `E x = (4/5, 3/5, 0)`. -/
example : eshelbyShearLinear E x 0 = 4 / 5 ∧ eshelbyShearLinear E x 1 = 3 / 5 ∧
    eshelbyShearLinear E x 2 = 0 := by
  norm_num [eshelbyShearLinear, E, x, Fin.sum_univ_three]

/-- Known answer: `xᵀ E x = 2 · (3/5) · (4/5) = 24/25`. -/
example : eshelbyShearQuadratic E x = 24 / 25 := by
  norm_num [eshelbyShearQuadratic, eshelbyShearLinear, E, x, Fin.sum_univ_three]

/-- Profiles `F s = s` and `G s = s - 1`, so `G 1 = 0` and `F' = G' = 1`. -/
lemma hF : HasDerivAt (fun s : ℝ => s) 1 1 := hasDerivAt_id' 1

lemma hG : HasDerivAt (fun s : ℝ => s - 1) 1 1 := by
  simpa using (hasDerivAt_id' (1 : ℝ)).sub_const 1

/-- Witness of the gradient formula for the component `∂₁ u₀`:
`F 1 · E₀₁ + 2 x₁ (E x)₀ + 2 x₁ (xᵀ E x) x₀ = 1 + 32/25 + 576/625 = 2001/625`. -/
example : HasDerivAt
    (fun t => eshelbyShearDisplacement E (fun s => s) (fun s => s - 1)
      (eshelbyShearCoordinateLine x 1 t) 0) (2001 / 625) 0 := by
  convert eshelby_shear_cartesian_gradient E (fun s => s) (fun s => s - 1) x 1 1
    x_radius hF hG (by norm_num) 0 1 using 1
  norm_num [eshelbyShearQuadratic, eshelbyShearLinear, E, x, Fin.sum_univ_three]

/-- Witness of the traction formula at `λ = μ = 1`, component `0`:
`μ (2F(1) + 2F') (E x)₀ + (2(λ+μ)F' + 2(λ+2μ)G') (xᵀ E x) x₀
 = 4 · 4/5 + 10 · 24/25 · 3/5 = 224/25`. -/
example :
    (1 : ℝ) * (∑ j, (deriv (fun t => eshelbyShearDisplacement E (fun s => s) (fun s => s - 1)
        (eshelbyShearCoordinateLine x j t) 0) 0 +
      deriv (fun t => eshelbyShearDisplacement E (fun s => s) (fun s => s - 1)
        (eshelbyShearCoordinateLine x 0 t) j) 0) * x j) +
      1 * (∑ j, deriv (fun t => eshelbyShearDisplacement E (fun s => s) (fun s => s - 1)
        (eshelbyShearCoordinateLine x j t) j) 0) * x 0 = 224 / 25 := by
  have hT := eshelby_shear_cartesian_traction E E_symm E_trace (fun s => s) (fun s => s - 1) x
    1 1 1 1 x_radius hF hG (by norm_num) 0
  simp only at hT
  refine hT.trans ?_
  norm_num [eshelbyShearQuadratic, eshelbyShearLinear, E, x, Fin.sum_univ_three]

end Coelestis.Elasticity.EshelbyShearCartesianGradientTest
