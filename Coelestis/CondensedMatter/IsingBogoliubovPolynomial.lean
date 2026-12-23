import Mathlib

/-!
# CD-23 · Characteristic polynomial of the off-diagonal Bogoliubov block

For a finite matrix A connecting the two Majorana sublattices, the
real symmetric Bogoliubov block has off-diagonal entries A and Aᵀ.
Block elimination gives the characteristic polynomial of AᵀA
evaluated at λ². Continuity includes the zero spectral parameter.
The many-body occupation convention is outside this result.
-/

set_option autoImplicit false

open Matrix
open scoped Matrix

namespace Coelestis.CondensedMatter

noncomputable def isingBogoliubovBlock {ι : Type*} (A : Matrix ι ι ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks 0 A Aᵀ 0

theorem ising_bogoliubov_determinant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (t : ℝ) :
    det (fromBlocks (t • (1 : Matrix ι ι ℝ)) (-A) (-Aᵀ) (t • 1)) =
      det (t ^ 2 • (1 : Matrix ι ι ℝ) - Aᵀ * A) := by
  let f (s : ℝ) := det (fromBlocks (s • (1 : Matrix ι ι ℝ)) (-A) (-Aᵀ) (s • 1))
  let g (s : ℝ) := det (s ^ 2 • (1 : Matrix ι ι ℝ) - Aᵀ * A)
  have hne : Set.EqOn f g ({0}ᶜ : Set ℝ) := by
    intro s hs
    have hs' : s ≠ 0 := by simpa using hs
    let P : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
      fromBlocks (1 : Matrix ι ι ℝ) 0 Aᵀ (s • 1)
    let M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
      fromBlocks (s • (1 : Matrix ι ι ℝ)) (-A) (-Aᵀ) (s • 1)
    have hPM : P * M = fromBlocks (s • (1 : Matrix ι ι ℝ)) (-A) 0
        (s ^ 2 • (1 : Matrix ι ι ℝ) - Aᵀ * A) := by
      dsimp only [P, M]
      rw [Matrix.fromBlocks_multiply]
      have hsI : (s • (1 : Matrix ι ι ℝ)) ^ 2 = s ^ 2 • 1 := by
        simp [pow_two, smul_mul_assoc, mul_smul_comm, smul_smul]
      simp [← pow_two, hsI, sub_eq_add_neg, add_comm]
    have hp : det P = s ^ Fintype.card ι := by
      simp [P, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul]
    have hdet := congrArg Matrix.det hPM
    rw [Matrix.det_mul, hp, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul,
      Matrix.det_one, mul_one] at hdet
    change s ^ Fintype.card ι * f s = s ^ Fintype.card ι * g s at hdet
    exact mul_left_cancel₀ (pow_ne_zero _ hs') hdet
  have hf : Continuous f := by
    unfold f
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    cases i <;> cases j <;> simp [Matrix.fromBlocks, Matrix.smul_apply] <;> fun_prop
  have hg : Continuous g := by
    unfold g
    apply Continuous.matrix_det
    fun_prop
  exact congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hf hg hne) t

theorem ising_bogoliubov_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    (isingBogoliubovBlock A).charpoly =
      (Aᵀ * A).charpoly.comp (Polynomial.X ^ 2) := by
  apply Polynomial.funext
  intro t
  rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, Matrix.eval_charpoly,
    Matrix.eval_charpoly]
  have hscalar (s : ℝ) : Matrix.scalar ι s = s • (1 : Matrix ι ι ℝ) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.scalar_apply, Matrix.one_apply, h]
  rw [hscalar, ← ising_bogoliubov_determinant]
  congr 1
  ext i j
  cases i <;> cases j <;>
    simp [isingBogoliubovBlock, Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply]

end Coelestis.CondensedMatter
