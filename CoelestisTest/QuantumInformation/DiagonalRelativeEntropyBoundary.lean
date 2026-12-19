import Coelestis.QuantumInformation.DiagonalRelativeEntropyBoundary

open Coelestis.QuantumInformation

example : diagonalRelativeTerm 0 0 = 0 := by simp [diagonalRelativeTerm]
example : diagonalRelativeTerm 1 1 = 0 := by simp [diagonalRelativeTerm]

example (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    diagonalRelativeTerm ((1 - t) * 0 + t * 0) ((1 - t) * 0 + t * 0) ≤
      (1 - t) * diagonalRelativeTerm 0 0 + t * diagonalRelativeTerm 0 0 :=
  diagonal_relative_term_joint_convex (by norm_num) (by norm_num) ht ht'
    (Or.inr ⟨rfl, rfl, rfl, rfl⟩)

example : diagonalRelativeTerm ((1 - (1 / 2 : ℝ)) * 1 + 1 / 2 * 2)
      ((1 - (1 / 2 : ℝ)) * 1 + 1 / 2 * 2) ≤
    (1 - (1 / 2 : ℝ)) * diagonalRelativeTerm 1 1 + 1 / 2 * diagonalRelativeTerm 2 2 :=
  diagonal_relative_term_joint_convex (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl ⟨by norm_num, by norm_num⟩)
