import Conjectures.SquareLatticeSAW
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A partially directed lower bound for square-lattice walks (PS-04)

Use east, south and north steps. After a vertical step the next step is east or
continues in the same vertical direction. Equal horizontal coordinates force
the intervening steps to be vertical and of one sign. Counting the legal words
by their state gives growth at least `1 + √2`. The bound is unconditional and
leaves the exponent `11/32` and the asymptotic amplitude open.
-/

set_option autoImplicit false

open Conjectures.SquareLatticeSAW Filter
open scoped Topology

namespace Coelestis.SoftMatter

/-- The codes 0, 1, 2 represent east, south, and north, respectively. -/
theorem square_saw_eastward_isSAW {n : ℕ} (word : Fin n → Fin 3)
    (h : ∀ i j : Fin n, j.val = i.val + 1 →
      word i = 0 ∨ word j = 0 ∨ word i = word j) :
    IsSAW (fun i => (word i).succ) := by
  sorry

/-- The partially directed subfamily supplies an exponential lower bound at every length. -/
theorem square_saw_count_one_add_sqrt_two_pow_le (n : ℕ) :
    (1 + Real.sqrt 2) ^ n ≤ (sawCount n : ℝ) := by
  sorry

/-- Bounds for the ordinary square-lattice connective constant. -/
theorem square_saw_connective_constant_ge_one_add_sqrt_two :
    ∃ μ : ℝ, 1 + Real.sqrt 2 ≤ μ ∧ μ ≤ 71 / 25 ∧
      Tendsto (fun n : ℕ => (sawCount n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 μ) ∧
      ∀ n : ℕ, 0 < n → μ ^ n ≤ (sawCount n : ℝ) := by
  sorry

end Coelestis.SoftMatter
