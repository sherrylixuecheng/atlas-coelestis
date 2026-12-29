import Coelestis.Elasticity.EshelbySphericalShearEquilibrium

set_option autoImplicit false
open Coelestis.Elasticity
open scoped BigOperators

private def shear : Fin 3 → Fin 3 → ℝ :=
  fun i j => if i = j then ![1, -1, 0] i else 0

private def pole : Fin 3 → ℝ := ![1, 0, 0]
private def exteriorPoint : Fin 3 → ℝ := ![2, 0, 0]

example : eshelbyExteriorShearProfile (2 / 9) (4 / 15) 3 5 1 = 22 / 45 := by
  rw [eshelby_exterior_shear_profile_eq _ _ _ _ 1 (by norm_num)]
  norm_num [eshelbyShearSquaredProfile]

example : deriv (fun t => (22 / 45) * eshelbyShearLinear shear
    (eshelbyShearCoordinateLine pole 0 t) 0) 0 = 22 / 45 := by
  rw [eshelby_spherical_shear_interior_gradient]
  norm_num [shear]

example :
    eshelbyCartesianNavier 1 1 (eshelbyShearDisplacement shear
      (eshelbyExteriorShearProfile (2 / 9) (2 * (2 / 3) / 5) 3 5)
      (eshelbyExteriorShearProfile (2 / 3) (-(2 / 3)) 5 7)) exteriorPoint 0 = 0 := by
  have h := eshelby_spherical_shear_exterior_equilibrium 1 1 (by norm_num) (by norm_num)
    shear (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [shear])
    (by norm_num [shear, Fin.sum_univ_three]) exteriorPoint
    (by norm_num [eshelbyShearRadiusSq, exteriorPoint, Fin.sum_univ_three]) 0
  norm_num at h ⊢
  exact h

-- ===== Appended 2026-12-25 by Claude Opus 5.5 medium (EA-14 sphere, general eigenstrain) =====

private def unitStrain : Fin 3 → Fin 3 → ℝ := fun i j => if i = j then 1 else 0

/-- Witness: the hypotheses hold together for `λ = μ = 1` and a pure dilatation. -/
example := eshelby_spherical_inclusion_strong_transmission 1 1 one_pos (by norm_num) unitStrain
  (by intro i j; by_cases h : i = j <;> simp [unitStrain, h, eq_comm])

/-- Known answer: for `λ = μ = 1` and `e = 1`, `B = 5/9` and the dilatational exterior
profile takes the value `B` on the unit sphere. -/
example : eshelbyExteriorShearProfile ((3 * 1 + 2 * 1) / (3 * (1 + 2 * 1)) * 1) 0 3 3 1 = 5 / 9 := by
  rw [eshelby_exterior_shear_profile_eq _ _ _ _ 1 (by norm_num)]
  norm_num [eshelbyShearSquaredProfile]
