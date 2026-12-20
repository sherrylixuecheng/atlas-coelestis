import Mathlib

/-!
# CP-06 · Exact finite Toeplitz determinant for the squared Ising symbol

For the rational symbol (1−k z⁻¹)/(1−k z), the Toeplitz coefficients
are (1−k²)kᵈ at d≥0, −k at d=−1, and zero otherwise. Multiplication
on the left by the unit lower-bidiagonal first-difference matrix makes
the matrix upper triangular. The diagonal is 1−k² followed by ones,
so the determinant is exactly 1−k² at every positive size. This is the
Szegő constant for the squared ordered-phase symbol. The determinant
of the physical square-root symbol requires its own analysis.
-/

set_option autoImplicit false
open Matrix
open scoped BigOperators Matrix

namespace CoelestisStatements.CriticalPhenomena

noncomputable def isingSquaredToeplitz (k : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => if j.val ≤ i.val then (1 - k ^ 2) * k ^ (i.val - j.val)
    else if j.val = i.val + 1 then -k else 0

private noncomputable def isingSquaredDifference (k : ℝ) (N : ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  1 - k • Matrix.of (fun i j => if i.val = j.val + 1 then 1 else 0)

private theorem ising_squared_difference_succ (k : ℝ) (N : ℕ)
    (i : Fin N) (j : Fin (N + 1)) :
    (isingSquaredDifference k (N + 1) * isingSquaredToeplitz k (N + 1)) i.succ j =
      isingSquaredToeplitz k (N + 1) i.succ j -
        k * isingSquaredToeplitz k (N + 1) i.castSucc j := by
  have he (a : Fin (N + 1)) : i.succ.val = a.val + 1 ↔ a = i.castSucc := by
    constructor
    · intro h
      exact Fin.ext (by simpa using Nat.add_right_cancel h.symm)
    · intro h
      simp [h]
  rw [isingSquaredDifference, sub_mul, smul_mul_assoc, one_mul]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.of_apply, he, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem ising_squared_difference_zero (k : ℝ) (N : ℕ) (j : Fin (N + 1)) :
    (isingSquaredDifference k (N + 1) * isingSquaredToeplitz k (N + 1)) 0 j =
      isingSquaredToeplitz k (N + 1) 0 j := by
  rw [isingSquaredDifference, sub_mul, smul_mul_assoc, one_mul]
  simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply]

theorem ising_squared_toeplitz_det (k : ℝ) (N : ℕ) :
    (isingSquaredToeplitz k (N + 1)).det = 1 - k ^ 2 := by
  let D := isingSquaredDifference k (N + 1)
  let A := isingSquaredToeplitz k (N + 1)
  have hTriD : D.IsLowerTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    have hval : i.val ≠ j.val + 1 := by
      change i.val < j.val at hij
      omega
    simp [D, isingSquaredDifference, Matrix.one_apply, hne, hval]
  have hDiagD (i : Fin (N + 1)) : D i i = 1 := by simp [D, isingSquaredDifference, Matrix.one_apply]
  have hDetD : D.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular D hTriD]
    simp only [hDiagD, Finset.prod_const_one]
  have hTri : (D * A).IsUpperTriangular := by
    intro i j hji
    refine Fin.cases (motive := fun t => j < t → (D * A) t j = 0) ?_ ?_ i hji
    · intro h
      exact (not_lt_of_ge (Fin.zero_le j) h).elim
    · intro a h
      have h₀ : j.val ≤ a.val := by
        change j.val < a.val + 1 at h
        omega
      have h₁ : j.val ≤ a.val + 1 := by omega
      have hd : a.val + 1 - j.val = a.val - j.val + 1 := by omega
      dsimp only [D, A]
      rw [ising_squared_difference_succ]
      simp only [isingSquaredToeplitz, Fin.val_castSucc, Fin.val_succ, h₀, h₁, if_true, hd,
        pow_succ]
      ring
  have hDiag0 : (D * A) 0 0 = 1 - k ^ 2 := by
    dsimp only [D, A]
    rw [ising_squared_difference_zero]
    simp [isingSquaredToeplitz]
  have hDiagS (i : Fin N) : (D * A) i.succ i.succ = 1 := by
    have hne : ¬ i.val + 1 ≤ i.val := by omega
    dsimp only [D, A]
    rw [ising_squared_difference_succ]
    simp only [isingSquaredToeplitz, Fin.val_succ, Fin.val_castSucc, le_rfl, if_true,
      Nat.sub_self, pow_zero, mul_one, hne, if_false]
    ring
  have h := det_of_isUpperTriangular hTri
  rw [Matrix.det_mul, hDetD, one_mul, Fin.prod_univ_succ, hDiag0] at h
  simpa only [hDiagS, Finset.prod_const_one, mul_one] using h

theorem ising_squared_toeplitz_det_ne_zero {k : ℝ} (hk : |k| < 1) (N : ℕ) :
    (isingSquaredToeplitz k (N + 1)).det ≠ 0 := by
  rw [ising_squared_toeplitz_det]
  have hbounds : -1 < k ∧ k < 1 := abs_lt.mp hk
  have hprod : 0 < (k + 1) * (1 - k) :=
    mul_pos (by linarith [hbounds.1]) (by linarith [hbounds.2])
  intro hzero
  nlinarith [hprod]

end CoelestisStatements.CriticalPhenomena
