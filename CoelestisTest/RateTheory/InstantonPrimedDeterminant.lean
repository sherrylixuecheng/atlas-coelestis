import Coelestis.RateTheory.InstantonPrimedDeterminant

/-!
# Tests for the primed determinant (RT-13)

* Known answer: for a `1 × 1` matrix the primed determinant is the empty product `1`, so the
  single eigenvalue of `!![a]` is `a`.
* Non-vacuity of `primedDet_eq_limit`: the zero `1 × 1` matrix has an exact zero mode, and
  `det(ε·1)/ε → det' = 1`.
* Non-vacuity of `det_eq_small_eigenvalue_mul_primedDet`: `diag(0, 2)` with `u = (1, 0)`,
  `A u = 0`, gives an eigenvalue `0` and `det = 0 · det'`.
-/

set_option autoImplicit false

open Filter Topology Matrix

namespace CoelestisTest.RateTheory

open Coelestis.RateTheory

theorem one_by_one_hermitian (a : ℝ) : (!![a] : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian := by
  ext i j
  fin_cases i; fin_cases j; simp

/-- Known answer: the primed determinant of a `1 × 1` matrix is `1`. -/
theorem primedDet_one_by_one (a : ℝ) : primedDet (one_by_one_hermitian a) 0 = 1 := by
  simp [primedDet]

/-- Known answer: the eigenvalue of `!![a]` is `a`. -/
theorem eigenvalue_one_by_one (a : ℝ) : (one_by_one_hermitian a).eigenvalues 0 = a := by
  have h := det_eq_eigenvalue_mul_primedDet _ (one_by_one_hermitian a) 0
  rw [primedDet_one_by_one, mul_one, Matrix.det_fin_one_of] at h
  exact h.symm

/-- Non-vacuity: the zero mode of the zero `1 × 1` matrix, `det(ε·1)/ε → 1`. -/
theorem zero_mode_limit :
    Tendsto (fun ε : ℝ => ((!![0] : Matrix (Fin 1) (Fin 1) ℝ) + ε • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det / ε)
      (𝓝[≠] 0) (𝓝 1) := by
  have h := primedDet_eq_limit _ (one_by_one_hermitian 0) 0 (eigenvalue_one_by_one 0)
  rwa [primedDet_one_by_one] at h

/-- Non-vacuity: `diag(0, 2)` and `u = (1, 0)`. -/
theorem diag_near_zero_mode :
    ∃ i, |(isHermitian_diagonal (![0, 2] : Fin 2 → ℝ)).eigenvalues i| ≤ 0 ∧
      (diagonal (![0, 2] : Fin 2 → ℝ)).det =
        (isHermitian_diagonal (![0, 2] : Fin 2 → ℝ)).eigenvalues i *
          primedDet (isHermitian_diagonal (![0, 2] : Fin 2 → ℝ)) i := by
  refine det_eq_small_eigenvalue_mul_primedDet _ _ ![1, 0] 0 le_rfl ?_ ?_
  · intro h
    have := congrFun h 0
    simp at this
  · simp [mulVec_diagonal, dotProduct, Fin.sum_univ_two]

end CoelestisTest.RateTheory
