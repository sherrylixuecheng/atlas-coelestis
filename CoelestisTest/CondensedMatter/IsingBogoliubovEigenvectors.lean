import Coelestis.CondensedMatter.IsingBogoliubovEigenvectors

open Matrix Coelestis.CondensedMatter
open scoped Matrix

example :
    ∃ «z₊» «z₋» : Unit ⊕ Unit → ℝ, «z₊» ≠ 0 ∧ «z₋» ≠ 0 ∧
      isingBogoliubovBlock (1 : Matrix Unit Unit ℝ) *ᵥ «z₊» = «z₊» ∧
      isingBogoliubovBlock (1 : Matrix Unit Unit ℝ) *ᵥ «z₋» = (-1 : ℝ) • «z₋» := by
  simpa using ising_bogoliubov_signed_modes (1 : Matrix Unit Unit ℝ)
    (fun _ => (1 : ℝ)) (by intro h; simpa using congrFun h ()) 1 (by norm_num) (by simp)

open Matrix Coelestis.CondensedMatter
open scoped Matrix BigOperators

-- Non-diagonal A = [[0, 2], [1, 0]]: AᵀA = diag(1, 4), v = e₂ with s = 2 gives modes at ±2.
example :
    ∃ «z₊» «z₋» : Fin 2 ⊕ Fin 2 → ℝ, «z₊» ≠ 0 ∧ «z₋» ≠ 0 ∧
      isingBogoliubovBlock !![(0 : ℝ), 2; 1, 0] *ᵥ «z₊» = (2 : ℝ) • «z₊» ∧
      isingBogoliubovBlock !![(0 : ℝ), 2; 1, 0] *ᵥ «z₋» = (-2 : ℝ) • «z₋» :=
  ising_bogoliubov_signed_modes !![(0 : ℝ), 2; 1, 0] ![0, 1]
    (fun h => by simpa using congrFun h 1) 2 (by norm_num)
    (by
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply] <;>
        norm_num)
