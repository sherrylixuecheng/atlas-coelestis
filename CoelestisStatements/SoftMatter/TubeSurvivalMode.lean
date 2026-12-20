import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# PS-11 · Survival in the symmetric absorbing tube walk

There are (m) lattice spacings between absorbing ends. The finite-step
survival probability is computed by backward conditioning: every
interior site averages its two neighbors, and absorbing ends give zero.
The first Dirichlet sine mode is multiplied at every step by
`cos (π / m)`. Comparison with this positive mode gives two-sided
survival bounds with the same geometric factor. For a segment with
`2 * N` spacings, its first-mode gap gives a limiting cubic inverse
rate when the mean holding time is proportional to `N`. The model
does not identify the microscopic renewal displacement.

Catalogue ID: PS-11. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.SoftMatter

/-- Survival through the step horizon for an unbiased walk killed at the tube ends. -/
noncomputable def tubeSurvival (m : ℕ) : ℕ → ℕ → ℝ
  | 0, i => if 0 < i ∧ i < m then 1 else 0
  | n + 1, i => if 0 < i ∧ i < m then
      (tubeSurvival m n (i - 1) + tubeSurvival m n (i + 1)) / 2 else 0

theorem tube_survival_first_mode_bounds (m : ℕ) (hm : 2 ≤ m) (n i : ℕ) (hi : i ≤ m) :
    let a := Real.pi / (m : ℝ)
    let mode := Real.cos a ^ n * Real.sin ((i : ℝ) * a)
    mode ≤ tubeSurvival m n i ∧ Real.sin a * tubeSurvival m n i ≤ mode := by
  sorry

/-- Cubic inverse first-mode rate for a holding-time scale `c * N`. -/
theorem tube_inverse_mode_rate_cubic (c : ℝ) :
    Tendsto (fun N : ℕ => (c * (N : ℝ) / (1 - Real.cos (Real.pi / (2 * (N : ℝ))))) /
      (N : ℝ) ^ 3) atTop (𝓝 (8 * c / Real.pi ^ 2)) := by
  sorry

end Coelestis.SoftMatter
