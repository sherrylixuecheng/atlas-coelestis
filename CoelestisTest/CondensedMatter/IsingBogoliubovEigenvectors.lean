import Coelestis.CondensedMatter.IsingBogoliubovEigenvectors

open Matrix Coelestis.CondensedMatter
open scoped Matrix

example :
    ∃ «z₊» «z₋» : Unit ⊕ Unit → ℝ, «z₊» ≠ 0 ∧ «z₋» ≠ 0 ∧
      isingBogoliubovBlock (1 : Matrix Unit Unit ℝ) *ᵥ «z₊» = «z₊» ∧
      isingBogoliubovBlock (1 : Matrix Unit Unit ℝ) *ᵥ «z₋» = (-1 : ℝ) • «z₋» := by
  simpa using ising_bogoliubov_signed_modes (1 : Matrix Unit Unit ℝ)
    (fun _ => (1 : ℝ)) (by intro h; simpa using congrFun h ()) 1 (by norm_num) (by simp)
