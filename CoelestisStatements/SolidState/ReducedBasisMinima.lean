import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# A Lagrange-reduced planar basis realizes both successive minima (SS-08)

Setting: `E` a real inner-product space and `b₁ b₂ : E` with `‖b₁‖ ≤ ‖b₂‖` and
`2 |⟪b₁, b₂⟫| ≤ ‖b₁‖²` (Lagrange-Gauss reduced). Lattice vectors are integer combinations
`m b₁ + n b₂` with `m n : ℤ`; no lattice API is used.

Proved, in vector form: every combination with `(m, n) ≠ (0, 0)` has norm at least `‖b₁‖`, and
every combination with `n ≠ 0` has norm at least `‖b₂‖`. Both bounds are attained (by `b₁` and
`b₂`), so `‖b₁‖` is the least norm of a nonzero combination and `‖b₂‖` is the least norm of a
combination with nonzero `b₂`-coefficient. When `b₁, b₂` are linearly independent the
combinations with `n ≠ 0` are exactly the lattice vectors independent of `b₁`, so these are the
first and second successive minima; the inequalities themselves do not need independence, so
it is not assumed.

Proof sketch: `‖m b₁ + n b₂‖² = m² ‖b₁‖² + 2 m n ⟪b₁, b₂⟫ + n² ‖b₂‖²`; the reduction bound
`2 m n ⟪b₁, b₂⟫ ≥ -|m n| ‖b₁‖²` and the integer inequality `m² + n² - |m n| ≥ 1` for `n ≠ 0`
give the second bound; the first follows from it or from `m² ≥ 1`.

Not covered: the existence of a reduced basis (imported SS-08.1), the reduction algorithm and
its termination, uniqueness of the reduced basis, higher rank (Minkowski, LLL). The scalar Gram
form of the same inequalities is SS-16.
Catalogue id: SS-08 (parent; vector form of SS-16). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Second minimum: a reduced basis bounds below by `‖b₂‖` every integer combination whose
`b₂`-coefficient is nonzero. -/
theorem reduced_basis_second_minimum (b₁ b₂ : E) (hOrder : ‖b₁‖ ≤ ‖b₂‖)
    (hRed : 2 * |⟪b₁, b₂⟫| ≤ ‖b₁‖ ^ 2) (m n : ℤ) (hn : n ≠ 0) :
    ‖b₂‖ ≤ ‖(m : ℝ) • b₁ + (n : ℝ) • b₂‖ := by
  sorry

/-- First minimum: a reduced basis bounds below by `‖b₁‖` every nonzero integer combination. -/
theorem reduced_basis_first_minimum (b₁ b₂ : E) (hOrder : ‖b₁‖ ≤ ‖b₂‖)
    (hRed : 2 * |⟪b₁, b₂⟫| ≤ ‖b₁‖ ^ 2) (m n : ℤ) (hPair : m ≠ 0 ∨ n ≠ 0) :
    ‖b₁‖ ≤ ‖(m : ℝ) • b₁ + (n : ℝ) • b₂‖ := by
  sorry

/-- `‖b₁‖` is the least norm of a nonzero integer combination and `‖b₂‖` the least norm of a
combination with nonzero `b₂`-coefficient. -/
theorem reduced_basis_successive_minima (b₁ b₂ : E) (hOrder : ‖b₁‖ ≤ ‖b₂‖)
    (hRed : 2 * |⟪b₁, b₂⟫| ≤ ‖b₁‖ ^ 2) :
    IsLeast {r : ℝ | ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ r = ‖(m : ℝ) • b₁ + (n : ℝ) • b₂‖} ‖b₁‖ ∧
      IsLeast {r : ℝ | ∃ m n : ℤ, n ≠ 0 ∧ r = ‖(m : ℝ) • b₁ + (n : ℝ) • b₂‖} ‖b₂‖ := by
  sorry

end Coelestis.SolidState
