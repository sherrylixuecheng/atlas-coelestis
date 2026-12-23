import Coelestis.SolidState.ReducedBasisMinima

/-! # Reduced-basis minima checks
The Gaussian-integer basis `1, I` of `ℂ`, viewed as a real inner-product space, is reduced:
equal norms and orthogonal vectors. Every nonzero Gaussian integer then has norm at least `1`,
and the minimum is attained at `1`. -/

namespace CoelestisTest.SolidState

open Coelestis.SolidState
open scoped RealInnerProductSpace

private lemma gaussian_order : ‖(1 : ℂ)‖ ≤ ‖Complex.I‖ := by
  simp

private lemma gaussian_reduced : 2 * |⟪(1 : ℂ), Complex.I⟫| ≤ ‖(1 : ℂ)‖ ^ 2 := by
  simp [Complex.inner]

example : (1 : ℝ) ≤ ‖((2 : ℤ) : ℝ) • (1 : ℂ) + ((-3 : ℤ) : ℝ) • Complex.I‖ := by
  have h := reduced_basis_first_minimum (1 : ℂ) Complex.I gaussian_order gaussian_reduced
    2 (-3) (Or.inl (by norm_num))
  simpa using h

example : ‖((1 : ℤ) : ℝ) • (1 : ℂ) + ((0 : ℤ) : ℝ) • Complex.I‖ = 1 := by
  simp

example : IsLeast {r : ℝ | ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧
    r = ‖(m : ℝ) • (1 : ℂ) + (n : ℝ) • Complex.I‖} ‖(1 : ℂ)‖ :=
  (reduced_basis_successive_minima (1 : ℂ) Complex.I gaussian_order gaussian_reduced).1

end CoelestisTest.SolidState
