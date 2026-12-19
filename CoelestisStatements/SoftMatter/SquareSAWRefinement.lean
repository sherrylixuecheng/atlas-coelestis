import CoelestisStatements.SoftMatter.SquareSAWGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Non-backtracking bound and the scaling base for square-lattice walks (PS-04)

Each nonempty self-avoiding walk on the square lattice starts in one of four directions.
Each later step has at most three choices, since it cannot undo the preceding step.
The resulting counting bound sharpens the connective-constant upper bound to 3.

If the FormalChem scaling ratio tends to a positive amplitude, taking nth roots removes
the amplitude and the polynomial factor. Hence the exponential base in the conjecture
must be the connective constant and strictly below 3. The ratio convergence with exponent 11/32 remains conjectural.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Conjectures.SquareLatticeSAW Filter
open scoped Topology

namespace Coelestis.SoftMatter

/-- Appending the next step advances the lattice position by its displacement. -/
theorem square_saw_point_succ {n : ℕ} (walk : Fin n → Fin 4) (i : Fin n) :
    sawPoint walk i.succ = sawPoint walk i.castSucc + sqStep (walk i) := by
  sorry

/-- Adjacent steps in a self-avoiding walk cannot be opposite. -/
theorem square_saw_no_immediate_reversal {n : ℕ} {walk : Fin (n + 1) → Fin 4}
    (hwalk : IsSAW walk) (j : Fin n) :
    walk j.succ ≠ flipStep (walk j.castSucc) := by
  sorry

/-- The first step has four choices and each subsequent step at most three. -/
theorem square_saw_count_le_four_mul_three_pow (n : ℕ) :
    sawCount (n + 1) ≤ 4 * 3 ^ n := by
  sorry

/-- The no-reversal count bounds the square-lattice connective constant by 3. -/
theorem square_saw_connective_constant_le_three :
    ∃ μ : ℝ, 2 ≤ μ ∧ μ ≤ 3 ∧
      Tendsto (fun n : ℕ => (sawCount n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 μ) ∧
      ∀ n : ℕ, 0 < n → μ ^ n ≤ (sawCount n : ℝ) := by
  sorry

/-- The roots of the count converge to the base of any positive scaling limit. -/
theorem square_saw_root_limit_of_scaling {A b : ℝ} (hA : 0 < A) (hb : 0 < b)
    (hscaling : Tendsto
      (fun n : ℕ => (sawCount n : ℝ) / (b ^ n * (n : ℝ) ^ ((11 : ℝ) / 32)))
      atTop (𝓝 A)) :
    Tendsto (fun n : ℕ => (sawCount n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 b) := by
  sorry

/-- FormalChem's conjecture is equivalent to positive-amplitude convergence at the
already determined connective constant. -/
theorem square_saw_scaling_iff_at_connective_constant {μ : ℝ}
    (hroot : Tendsto (fun n : ℕ => (sawCount n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 μ)) :
    NienhuisSquareLatticeScaling ↔
      ∃ A : ℝ, 0 < A ∧
        Tendsto
          (fun n : ℕ => (sawCount n : ℝ) / (μ ^ n * (n : ℝ) ^ ((11 : ℝ) / 32)))
          atTop (𝓝 A) := by
  sorry

/-- A positive scaling amplitude with exponent 11/32 forces its base below 3. -/
theorem square_saw_scaling_base_lt_three {A b : ℝ} (hA : 0 < A) (hb : 0 < b)
    (hscaling : Tendsto
      (fun n : ℕ => (sawCount n : ℝ) / (b ^ n * (n : ℝ) ^ ((11 : ℝ) / 32)))
      atTop (𝓝 A)) : b < 3 := by
  sorry

end Coelestis.SoftMatter
