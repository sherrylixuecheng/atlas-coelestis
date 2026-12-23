import Coelestis.CriticalPhenomena.MerminWagnerOperatorModes

open Coelestis.CriticalPhenomena Matrix
open scoped Matrix

example (A : Matrix (Fin 2) (Fin 2) ℂ) :
    0 ≤ (mwAverage (fun _ => 1) (Aᴴ * A + A * Aᴴ)).re := by
  have h := mw_gibbs_mode (fun _ => 1) (fun _ => 0) 2 (fun _ => one_pos)
    (by norm_num) (by intros; simp) A 0 0 1 one_pos
    (by simp) (by simp [mwAverage, Ring.lie_def])
  norm_num at h
  exact h

/-! A nondegenerate two-level Gibbs state: energies (0, 1) at β = 1 give weights
(1, e⁻¹). With the raising operator C = E₁₂ and A = C† = E₂₁, the commutator
[C, A] = diag(1, −1) has average 1 − e⁻¹ ≠ 0, the double commutator has the same
average, and the intensity is 1 + e⁻¹. The mode bound reads 1 − e⁻¹ ≤ (1 + e⁻¹)/2. -/

private noncomputable def twoLevelWeight : Fin 2 → ℝ := ![1, Real.exp (-1)]

private def twoLevelEnergy : Fin 2 → ℝ := ![0, 1]

private def raising : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

private def lowering : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

private theorem twoLevel_gibbs (i j : Fin 2) :
    Real.log (twoLevelWeight i / twoLevelWeight j) =
      1 * (twoLevelEnergy j - twoLevelEnergy i) := by
  fin_cases i <;> fin_cases j <;>
    simp [twoLevelWeight, twoLevelEnergy, Real.log_div, Real.log_exp, Real.exp_ne_zero]

private theorem raising_conj : raisingᴴ = lowering := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [raising, lowering]

private theorem commutator_average :
    mwAverage twoLevelWeight ⁅raising, lowering⁆ = ((1 - Real.exp (-1) : ℝ) : ℂ) := by
  simp [mwAverage, Ring.lie_def, raising, lowering, twoLevelWeight, Fin.sum_univ_two,
    Matrix.mul_apply]
  ring

private theorem double_commutator_eq :
    ⁅raising, ⁅diagonal (fun i => (twoLevelEnergy i : ℂ)), lowering⁆⁆ = ⁅raising, lowering⁆ := by
  have hD : diagonal (fun i => (twoLevelEnergy i : ℂ)) = !![0, 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [twoLevelEnergy, Matrix.diagonal_apply]
  rw [hD]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Ring.lie_def, raising, lowering, twoLevelEnergy, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.diagonal_apply, Matrix.sub_apply]

private theorem double_commutator_average :
    mwAverage twoLevelWeight
        ⁅raising, ⁅diagonal (fun i => (twoLevelEnergy i : ℂ)), raisingᴴ⁆⁆ =
      ((1 - Real.exp (-1) : ℝ) : ℂ) := by
  rw [raising_conj, double_commutator_eq, commutator_average]

private theorem cexp_neg_one_re : (Complex.exp (-1)).re = Real.exp (-1) := by
  simpa using Complex.exp_ofReal_re (-1)

private theorem intensity_average :
    (mwAverage twoLevelWeight (loweringᴴ * lowering + lowering * loweringᴴ)).re =
      1 + Real.exp (-1) := by
  have hconj : loweringᴴ = raising := by
    rw [← raising_conj, Matrix.conjTranspose_conjTranspose]
  rw [hconj]
  simp [mwAverage, raising, lowering, twoLevelWeight, Fin.sum_univ_two, cexp_neg_one_re]

example : (1 - Real.exp (-1)) ^ 2 * (1 - Real.exp (-1))⁻¹ ≤ 1 / 2 * (1 + Real.exp (-1)) ∧
    1 - Real.exp (-1) ≠ 0 := by
  have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hd : 0 < 1 - Real.exp (-1) := by linarith
  refine ⟨?_, hd.ne'⟩
  have h := mw_gibbs_mode twoLevelWeight twoLevelEnergy 1
    (fun i => by fin_cases i <;> simp [twoLevelWeight, Real.exp_pos]) one_pos twoLevel_gibbs
    lowering raising (1 - Real.exp (-1)) (1 - Real.exp (-1)) hd
    (by rw [commutator_average, Complex.norm_real, Real.norm_eq_abs])
    (by simp [double_commutator_average, cexp_neg_one_re])
  rwa [intensity_average] at h
