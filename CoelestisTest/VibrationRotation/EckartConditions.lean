import Coelestis.VibrationRotation.EckartConditions
import Mathlib.Algebra.Order.Star.Real

/-!
# Tests for VR-02 · Eckart conditions

1. **Trivial case `r = a`.** For any centred reference (`Σ m a = 0`, `Σ m ≠ 0`) and `r = a`, the
   identity frame `C = 1` satisfies the rotational Eckart condition and minimises the deviation
   (deviation `0`).
2. **Diatomic known answer.** Two unit masses with reference `a = (0, 0, ±1)` and instantaneous
   positions `r = (±2, 0, 0)` (the bond rotated from `z` onto `x` and stretched). The centre of
   mass is `0`, `A = 4 e_x e_zᵀ`, the identity frame violates the rotational Eckart condition, and
   the quarter turn about `y` taking `z` to `x` satisfies it.
3. **Non-vacuity of the uniqueness hypotheses (tetrahedral reference).** Four unit masses at the
   alternate cube corners `(1,1,1), (1,−1,−1), (−1,1,−1), (−1,−1,1)` with `r = a`: `A = 4·1`,
   `det A = 64 > 0`, `1ᵀA` is positive definite, and the identity is the unique minimiser.
-/

namespace Coelestis.VibrationRotation.EckartTest

open Matrix Coelestis.VibrationRotation

/-- A centred reference has its centre of mass at the origin. -/
private theorem centreOfMass_eq_zero {N : ℕ} (m : Fin N → ℝ) (a : Fin N → Fin 3 → ℝ)
    (ha : ∑ α, m α • a α = 0) : centreOfMass m a = 0 := by
  simp [centreOfMass, ha]

/-- Test 1a: for `r = a` the identity frame satisfies the rotational Eckart condition. -/
private theorem rotationalEckart_one_self {N : ℕ} (m : Fin N → ℝ) (a : Fin N → Fin 3 → ℝ)
    (ha : ∑ α, m α • a α = 0) : RotationalEckart m a a 1 := by
  rw [rotationalEckart_iff_isSymm, transpose_one, Matrix.one_mul, eckartMatrix,
    centreOfMass_eq_zero m a ha]
  simp only [sub_zero]
  refine Matrix.IsSymm.ext fun i j => ?_
  simp [Matrix.sum_apply, vecMulVec_apply, mul_comm]

/-- Test 1b: for `r = a` with nonnegative masses the identity frame minimises the deviation. -/
private theorem isMinOn_one_self {N : ℕ} (m : Fin N → ℝ) (a : Fin N → Fin 3 → ℝ)
    (hm : ∀ α, 0 ≤ m α) (ha : ∑ α, m α • a α = 0) :
    IsMinOn (eckartDeviation m a a) SO3 1 := by
  have h0 : eckartDeviation m a a 1 = 0 := by
    simp [eckartDeviation, centreOfMass_eq_zero m a ha]
  refine isMinOn_iff.2 fun C _ => ?_
  rw [h0, eckartDeviation]
  refine Finset.sum_nonneg fun α _ => mul_nonneg (hm α) ?_
  simp only [dotProduct, Fin.sum_univ_three]
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

/-! ### Diatomic -/

/-- Unit masses. -/
private def mDi : Fin 2 → ℝ := ![1, 1]

/-- Reference bond along `z`. -/
private def aDi : Fin 2 → Fin 3 → ℝ := ![![0, 0, 1], ![0, 0, -1]]

/-- Instantaneous bond along `x`, stretched to length `4`. -/
private def rDi : Fin 2 → Fin 3 → ℝ := ![![2, 0, 0], ![-2, 0, 0]]

/-- Quarter turn about `y`: `C e_z = e_x`. -/
private def CDi : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 1, 0; -1, 0, 0]

private theorem centreOfMass_rDi : centreOfMass mDi rDi = 0 := by
  funext k; fin_cases k <;> simp [centreOfMass, mDi, rDi, Fin.sum_univ_two]

/-- Test 2a: the Eckart matrix of the diatomic is `4 e_x e_zᵀ`. -/
private theorem eckartMatrix_di : eckartMatrix mDi aDi rDi = !![0, 0, 4; 0, 0, 0; 0, 0, 0] := by
  rw [eckartMatrix, centreOfMass_rDi]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.sum_apply, Fin.sum_univ_two, vecMulVec_apply, mDi, aDi, rDi]; norm_num

private theorem CDi_mem : CDi ∈ SO3 := by
  show CDi ∈ specialOrthogonalGroup (Fin 3) ℝ
  refine mem_specialOrthogonalGroup_iff.2 ⟨(mem_orthogonalGroup_iff (Fin 3) ℝ).2 ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [CDi, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [CDi, det_fin_three]

/-- Test 2b: the identity frame violates the rotational Eckart condition for the diatomic. -/
private theorem not_rotationalEckart_one_di : ¬ RotationalEckart mDi aDi rDi 1 := by
  rw [rotationalEckart_iff_isSymm, transpose_one, Matrix.one_mul, eckartMatrix_di]
  intro h
  have := h.apply 0 2
  simp at this

/-- Test 2c: the quarter turn about `y` satisfies the rotational Eckart condition. -/
private theorem rotationalEckart_CDi : RotationalEckart mDi aDi rDi CDi := by
  rw [rotationalEckart_iff_isSymm, eckartMatrix_di]
  refine Matrix.IsSymm.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [CDi, Matrix.mul_apply, Fin.sum_univ_three]

/-! ### Tetrahedral reference -/

/-- Unit masses. -/
private def mT : Fin 4 → ℝ := ![1, 1, 1, 1]

/-- Alternate cube corners: a centred, non-planar reference. -/
private def aT : Fin 4 → Fin 3 → ℝ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

private theorem sum_aT : ∑ α, mT α • aT α = 0 := by
  funext k; fin_cases k <;> simp [mT, aT, Fin.sum_univ_four]

/-- Test 3a: the Eckart matrix of the undistorted tetrahedron is `4 · 1`. -/
private theorem eckartMatrix_T : eckartMatrix mT aT aT = (4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [eckartMatrix, centreOfMass_eq_zero mT aT sum_aT]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.sum_apply, Fin.sum_univ_four, vecMulVec_apply, mT, aT] <;> norm_num

/-- Test 3b: the hypotheses of the uniqueness theorems hold together. -/
private theorem uniqueness_hyps_T :
    (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ SO3 ∧ 0 < (eckartMatrix mT aT aT).det ∧
      ((1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * eckartMatrix mT aT aT).PosDef := by
  refine ⟨Submonoid.one_mem _, ?_, ?_⟩
  · rw [eckartMatrix_T, det_smul, det_one]; norm_num
  · rw [transpose_one, Matrix.one_mul, eckartMatrix_T]
    exact PosDef.one.smul (by norm_num)

/-- Test 3c: for the undistorted tetrahedron the identity is the unique best-fit frame. -/
example : ∀ C ∈ SO3, IsMinOn (eckartDeviation mT aT aT) SO3 C → C = 1 := by
  intro C hC hmin
  by_contra hne
  have hlt := eckartDeviation_lt_of_posDef mT aT aT uniqueness_hyps_T.1 uniqueness_hyps_T.2.2
    hC hne
  have := isMinOn_iff.1 hmin 1 uniqueness_hyps_T.1
  linarith

/-- Test 3d: the general existence-uniqueness theorem applies to the tetrahedron. -/
example : ∃! C, C ∈ SO3 ∧ IsMinOn (eckartDeviation mT aT aT) SO3 C :=
  existsUnique_isMinOn_eckartDeviation mT aT aT uniqueness_hyps_T.2.1

end Coelestis.VibrationRotation.EckartTest
