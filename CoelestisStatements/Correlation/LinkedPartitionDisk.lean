import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# CR-18 · A zero-free disk for the commuting finite partition ratio

For diagonal commuting energy and perturbation operators the normalized
partition ratio is a positive weighted sum of exponential perturbations.
A uniform bound L on their scaled magnitudes controls the deviation
from one by 2 |z| L in a neighborhood of the reference point. The
partition ratio is therefore nonzero on |z| L < 1/2, a quantitative
domain available for a local logarithm. This does not cover
noncommuting operators or the thermodynamic limit.
-/
namespace Coelestis.Correlation

open Complex Finset

/-- The finite normalized diagonal partition ratio is nonzero in the stated disk. -/
theorem linked_partition_zero_free {ι : Type*} [Fintype ι] (p : ι → ℝ) (v : ι → ℂ)
    (hp : ∀ i, 0 ≤ p i) (hNorm : ∑ i, p i = 1) {z : ℂ} {L : ℝ}
    (hv : ∀ i, ‖v i‖ ≤ L) (hDisk : ‖z‖ * L < 1 / 2) :
    (∑ i, (p i : ℂ) * exp (z * v i)) ≠ 0 := by
  sorry

end Coelestis.Correlation
