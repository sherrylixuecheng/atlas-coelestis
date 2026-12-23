import Coelestis.Elasticity.YieldCriteria

/-!
# Tests for EA-40 · von Mises (J₂) and Tresca yield criteria

1. **The hypotheses can hold together**: the identity and a quarter-turn about the third axis are
   orthogonal (`Qᵀ Q = 1`); a diagonal stress is symmetric, so the bound theorems apply to it.
2. **Known answer, pure shear** (principal stresses `1, −1, 0`): `σ_T = 2`, `σ_vM = √3`, and the
   lower bound `(√3 / 2) σ_T ≤ σ_vM` holds with equality.
3. **Known answer, uniaxial compression** `s = −5`: `σ_vM = σ_T = 5`.
4. **Known answer, triaxial** (principal stresses `3, 1, 0`): `σ_T = 3`, `σ_vM = √7`.
5. **Hydrostatic stress** `c 1` has `σ_vM = 0` (via the hydrostatic invariance and `σ = 0`).
-/

namespace Coelestis.Elasticity.Test

open Coelestis.Elasticity Matrix

/-- The identity frame is orthogonal. -/
private theorem one_orth : (1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * 1 = 1 := by simp

/-- A quarter-turn about the third axis. -/
private noncomputable def quarterTurn : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 1]

/-- The quarter-turn is orthogonal. -/
private theorem quarterTurn_orth : quarterTurnᵀ * quarterTurn = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quarterTurn, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

/-- Pure shear in principal axes. -/
private noncomputable def pureShear : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, -1, 0]

/-- A diagonal stress is symmetric. -/
private theorem pureShear_symm : pureShearᵀ = pureShear := diagonal_transpose _

private theorem pureShear_tresca : trescaStress pureShear = 2 := by
  rw [pureShear, trescaStress_diagonal]
  show max (max |(1 : ℝ) - (-1)| |(-1 : ℝ) - 0|) |(0 : ℝ) - 1| = 2
  have e1 : |(1 : ℝ) - (-1)| = 2 := by norm_num
  have e2 : |(-1 : ℝ) - 0| = 1 := by norm_num
  have e3 : |(0 : ℝ) - 1| = 1 := by norm_num
  rw [e1, e2, e3, max_eq_left (by norm_num : (1 : ℝ) ≤ 2), max_eq_left (by norm_num : (1 : ℝ) ≤ 2)]

private theorem pureShear_vonMises : vonMisesStress pureShear = Real.sqrt 3 := by
  rw [pureShear, vonMisesStress_diagonal]
  show Real.sqrt ((((1 : ℝ) - (-1)) ^ 2 + ((-1 : ℝ) - 0) ^ 2 + ((0 : ℝ) - 1) ^ 2) / 2) =
    Real.sqrt 3
  congr 1
  norm_num

/-- Pure shear attains the lower bound. -/
example : Real.sqrt 3 / 2 * trescaStress pureShear = vonMisesStress pureShear := by
  rw [pureShear_tresca, pureShear_vonMises]
  ring

/-- The bound theorems apply to pure shear. -/
example : vonMisesStress pureShear ≤ trescaStress pureShear :=
  vonMisesStress_le_trescaStress _ pureShear_symm

example : Real.sqrt 3 / 2 * trescaStress pureShear ≤ vonMisesStress pureShear :=
  sqrt_three_div_two_mul_trescaStress_le_vonMisesStress _ pureShear_symm

/-- Rotating pure shear by a quarter-turn leaves the Tresca stress at `2`. -/
example : trescaStress (quarterTurn * pureShear * quarterTurnᵀ) = 2 := by
  rw [trescaStress_conj_orthogonal _ _ quarterTurn_orth, pureShear_tresca]

/-- Uniaxial compression of magnitude `5`. -/
example : vonMisesStress ((1 : Matrix (Fin 3) (Fin 3) ℝ) * diagonal ![-5, 0, 0] * 1ᵀ) = 5 := by
  rw [vonMisesStress_uniaxial (-5) 1 one_orth]
  norm_num

example : trescaStress (quarterTurn * diagonal ![-5, 0, 0] * quarterTurnᵀ) = 5 := by
  rw [trescaStress_uniaxial (-5) quarterTurn quarterTurn_orth]
  norm_num

/-- Triaxial stress with principal values `3, 1, 0`. -/
example : vonMisesStress (diagonal ![3, 1, 0]) = Real.sqrt 7 := by
  rw [vonMisesStress_diagonal]
  show Real.sqrt ((((3 : ℝ) - 1) ^ 2 + ((1 : ℝ) - 0) ^ 2 + ((0 : ℝ) - 3) ^ 2) / 2) = Real.sqrt 7
  congr 1
  norm_num

example : principalTresca ![3, 1, 0] = 3 := by
  show max (max |(3 : ℝ) - 1| |(1 : ℝ) - 0|) |(0 : ℝ) - 3| = 3
  have e1 : |(3 : ℝ) - 1| = 2 := by norm_num
  have e2 : |(1 : ℝ) - 0| = 1 := by norm_num
  have e3 : |(0 : ℝ) - 3| = 3 := by norm_num
  rw [e1, e2, e3, max_eq_left (by norm_num : (1 : ℝ) ≤ 2), max_eq_right (by norm_num : (2 : ℝ) ≤ 3)]

/-- A purely hydrostatic stress has zero von Mises stress. -/
example (c : ℝ) : vonMisesStress (c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 := by
  have h := vonMisesStress_add_hydrostatic (0 : Matrix (Fin 3) (Fin 3) ℝ) c
  rw [zero_add] at h
  rw [h, ← diagonal_zero, vonMisesStress_diagonal]
  simp

end Coelestis.Elasticity.Test
