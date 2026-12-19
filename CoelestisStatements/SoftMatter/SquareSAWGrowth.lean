import Conjectures.SquareLatticeSAW

/-!
# Exponential growth of square-lattice self-avoiding walks (PS-04)

For ordinary nearest-neighbor walks on the square lattice started at the origin, cutting a
self-avoiding walk yields two self-avoiding step sequences. The two positive coordinate steps
give a family of distinct self-avoiding walks of every length. Submultiplicativity and these
bounds imply convergence of the nth roots. The Nienhuis power correction and amplitude
remain conjectural.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Conjectures.SquareLatticeSAW Filter
open scoped Topology

namespace Coelestis.SoftMatter

/-- Cutting a walk into two blocks gives a submultiplicative counting bound. -/
theorem square_saw_count_submultiplicative (m n : ℕ) :
    sawCount (m + n) ≤ sawCount m * sawCount n := by
  sorry

/-- All walks using only the positive coordinate directions are self-avoiding. -/
theorem square_saw_count_two_pow_le (n : ℕ) : 2 ^ n ≤ sawCount n := by
  sorry

/-- The connective constant is the infimum of the positive-length nth roots.
The two-step count gives the upper bound. -/
theorem square_saw_connective_constant :
    ∃ μ : ℝ, 2 ≤ μ ∧ μ ≤ Real.sqrt 12 ∧
      Tendsto (fun n : ℕ => (sawCount n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 μ) ∧
      ∀ n : ℕ, 0 < n → μ ^ n ≤ (sawCount n : ℝ) := by
  sorry

end Coelestis.SoftMatter
