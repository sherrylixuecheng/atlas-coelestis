import Coelestis.CriticalPhenomena.FSSReflectionCauchySchwarz

/-!
# CP-18 · Two reflection steps on a four-block torus

Number four blocks in cyclic order and give each a local weight label.
The partition weight has a reflected-kernel representation along each
of the two cuts through opposite edges. Along each cut the Gibbs kernel
joins the two halves in reverse block order. Applying reflection
Cauchy–Schwarz along one cut and then the other gives the four-block
chessboard estimate. The partition representation is an explicit
hypothesis for each cut. Larger tori and Gaussian domination are separate.
-/

set_option autoImplicit false
open Matrix
open scoped Matrix BigOperators

namespace Coelestis.CriticalPhenomena

theorem fss_four_block_chessboard {ι κ α : Type*} [Fintype ι]
    (S₁ S₂ : Finset κ) (J₁ J₂ : κ → ℝ)
    (hJ₁ : ∀ k ∈ S₁, 0 ≤ J₁ k) (hJ₂ : ∀ k ∈ S₂, 0 ≤ J₂ k)
    (u₁ u₂ : κ → ι → ℝ) (W₁ W₂ : α → α → ι → ℝ)
    (Z : α → α → α → α → ℝ) (hZ : ∀ a b c d, 0 ≤ Z a b c d)
    (hCut₁ : ∀ a b c d, Z a b c d = W₁ a b ⬝ᵥ
      ((Matrix.of fun i j => Real.exp (∑ k ∈ S₁, J₁ k * (u₁ k i * u₁ k j))) *ᵥ W₁ d c))
    (hCut₂ : ∀ a b c d, Z a b c d = W₂ b c ⬝ᵥ
      ((Matrix.of fun i j => Real.exp (∑ k ∈ S₂, J₂ k * (u₂ k i * u₂ k j))) *ᵥ W₂ a d))
    (a b c d : α) :
    Z a b c d ^ 4 ≤ Z a a a a * Z b b b b * Z c c c c * Z d d d d := by
  have h₀ : Z a b c d ^ 2 ≤ Z a b b a * Z d c c d := by
    rw [hCut₁ a b c d, hCut₁ a b b a, hCut₁ d c c d]
    exact fss_reflection_cauchy_schwarz S₁ J₁ hJ₁ u₁ (W₁ a b) (W₁ d c)
  have h₁ (x y : α) : Z x y y x ^ 2 ≤ Z y y y y * Z x x x x := by
    rw [hCut₂ x y y x, hCut₂ y y y y, hCut₂ x x x x]
    exact fss_reflection_cauchy_schwarz S₂ J₂ hJ₂ u₂ (W₂ y y) (W₂ x x)
  calc
    _ = (Z a b c d ^ 2) ^ 2 := by ring
    _ ≤ (Z a b b a * Z d c c d) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h₀ 2
    _ = (Z a b b a) ^ 2 * (Z d c c d) ^ 2 := mul_pow _ _ _
    _ ≤ (Z b b b b * Z a a a a) * (Z c c c c * Z d d d d) :=
      mul_le_mul (h₁ a b) (h₁ d c) (sq_nonneg _) (mul_nonneg (hZ b b b b) (hZ a a a a))
    _ = _ := by ring

end Coelestis.CriticalPhenomena
