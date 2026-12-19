import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# Successive minima of a Gauss-reduced planar basis (SS-16)

For a rank-two basis b₁, b₂, take dᵢ = ‖bᵢ‖² and c = ⟪b₁, b₂⟫.
The reduced Gram conditions d₁ ≤ d₂ and 2|c| ≤ d₁ bound the mixed term
in every integer linear combination. A lattice vector independent of b₁ has
a nonzero second coefficient and length at least ‖b₂‖. Every nonzero integer multiple of b₁
has length at least ‖b₁‖. The theorems use the scalar Gram coefficients.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

open scoped RealInnerProductSpace

/-- Every combination with nonzero second coefficient has squared length at least d₂. -/
theorem gauss_reduced_second_length (d₁ d₂ c : ℝ) (h : 0 ≤ d₁) (hOrder : d₁ ≤ d₂)
    (hRed : 2 * |c| ≤ d₁) (m n : ℤ) (hn : n ≠ 0) :
    d₂ ≤ (m : ℝ) ^ 2 * d₁ + 2 * ((m : ℝ) * n) * c + (n : ℝ) ^ 2 * d₂ := by
  sorry

/-- The first reduced basis vector is shortest among nonzero integer combinations. -/
theorem gauss_reduced_first_length (d₁ d₂ c : ℝ) (h : 0 ≤ d₁) (hOrder : d₁ ≤ d₂)
    (hRed : 2 * |c| ≤ d₁) (m n : ℤ) (hPair : m ≠ 0 ∨ n ≠ 0) :
    d₁ ≤ (m : ℝ) ^ 2 * d₁ + 2 * ((m : ℝ) * n) * c + (n : ℝ) ^ 2 * d₂ := by
  sorry

end Coelestis.SolidState
