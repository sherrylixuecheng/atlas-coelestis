import Mathlib

/-!
# Off-pole Navier residual of the Kelvin point-force kernel (EA-21)

Take w = 1/|x| with its supplied first and second Cartesian derivatives,
and form the Hessian of the numerator of the Kelvin displacement by the
product rule. Contracting its indices gives the Laplacian and gradient
of divergence. These cancel in the isotropic Navier operator for the
Kelvin coefficient α = 3−4ν. The radial Cartesian jet and the
distributional point force at the pole are separate.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open scoped BigOperators

/-- Cartesian Kronecker delta used in the radial jets. -/
private noncomputable def delta (i j : Fin 3) : ℝ := if i = j then 1 else 0

/-- The product-rule Hessian for α Fᵢw + xᵢ(F·x)w³, with w = |x|⁻¹. -/
noncomputable def kelvinHessianJet (α w : ℝ) (x F : Fin 3 → ℝ)
    (i j k : Fin 3) : ℝ :=
  let s := ∑ l, x l * F l
  let wj := -x j * w ^ 3
  let wk := -x k * w ^ 3
  let wjk := 3 * x j * x k * w ^ 5 - delta j k * w ^ 3
  α * F i * wjk + (delta i j * F k + delta i k * F j) * w ^ 3 +
    3 * (delta i j * s + x i * F j) * w ^ 2 * wk +
    3 * (delta i k * s + x i * F k) * w ^ 2 * wj +
      x i * s * (6 * w * wj * wk + 3 * w ^ 2 * wjk)

/-- The Laplacian and gradient of divergence of the Kelvin displacement jet. -/
theorem kelvin_hessian_contractions (α w : ℝ) (x F : Fin 3 → ℝ)
    (hRadius : (∑ j, x j ^ 2) * w ^ 2 = 1) (i : Fin 3) :
    let Q := F i * w ^ 3 - 3 * x i * (∑ l, x l * F l) * w ^ 5
    (∑ j, kelvinHessianJet α w x F i j j) = 2 * Q ∧
    (∑ j, kelvinHessianJet α w x F j j i) = (1 - α) * Q := by
  dsimp only
  have hSquare := hRadius
  simp only [Fin.sum_univ_three] at hSquare
  fin_cases i <;> constructor <;> norm_num [kelvinHessianJet, delta, Fin.sum_univ_three]
  · linear_combination
        (3 * α * F 0 * w ^ 3 + 15 * x 0 * (x 0 * F 0 + x 1 * F 1 + x 2 * F 2) * w ^ 5) * hSquare
  · linear_combination
        (-3 * F 0 * w ^ 3 + 15 * x 0 * (x 0 * F 0 + x 1 * F 1 + x 2 * F 2) * w ^ 5) * hSquare
  · linear_combination
        (3 * α * F 1 * w ^ 3 + 15 * x 1 * (x 0 * F 0 + x 1 * F 1 + x 2 * F 2) * w ^ 5) * hSquare
  · linear_combination
        (-3 * F 1 * w ^ 3 + 15 * x 1 * (x 0 * F 0 + x 1 * F 1 + x 2 * F 2) * w ^ 5) * hSquare
  · linear_combination
        (3 * α * F 2 * w ^ 3 + 15 * x 2 * (x 0 * F 0 + x 1 * F 1 + x 2 * F 2) * w ^ 5) * hSquare
  · linear_combination
        (-3 * F 2 * w ^ 3 + 15 * x 2 * (x 0 * F 0 + x 1 * F 1 + x 2 * F 2) * w ^ 5) * hSquare

/-- Every off-pole Kelvin jet has zero isotropic Navier residual. -/
theorem kelvin_navier_jet_zero (ν w : ℝ) (x F : Fin 3 → ℝ)
    (hRadius : (∑ j, x j ^ 2) * w ^ 2 = 1) (i : Fin 3) :
    (1 - 2 * ν) * (∑ j, kelvinHessianJet (3 - 4 * ν) w x F i j j) +
      (∑ j, kelvinHessianJet (3 - 4 * ν) w x F j j i) = 0 := by
  have h := kelvin_hessian_contractions (3 - 4 * ν) w x F hRadius i
  dsimp only at h
  rw [h.1, h.2]
  ring

end Coelestis.Elasticity
