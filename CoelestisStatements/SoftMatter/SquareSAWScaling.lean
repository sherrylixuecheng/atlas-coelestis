import Conjectures.SquareLatticeSAW
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# A ratio criterion for square-lattice walk scaling (PS-04)

For a positive count sequence, subtract the log of the exponential base and the
proposed first-order power correction from each log ratio. Telescoping, together
with the Euler–Mascheroni limit, gives a positive scaling amplitude exactly when
the ordinary partial sums of the signed remainder converge. For square-lattice
self-avoiding walks the base is the connective constant and the correction is
11/32. Absolute summability and an eventual power bound of order −1−δ, δ > 0,
are sufficient inputs. Establishing these inputs for the lattice counts remains
open here.
-/

set_option autoImplicit false

open Conjectures.SquareLatticeSAW Filter
open scoped Topology BigOperators

namespace Coelestis.SoftMatter

/-- The log-ratio remainder for the transition from length `k + 1` to `k + 2`. -/
noncomputable def logRatioRemainder (a : ℕ → ℝ) (μ α : ℝ) (k : ℕ) : ℝ :=
  Real.log (a (k + 1 + 1) / a (k + 1)) - Real.log μ - α / ((k : ℝ) + 1)

/-- Ordinary convergence of the signed remainders is equivalent to positive-amplitude scaling. -/
theorem positive_scaling_iff_log_ratio_partial_sums {a : ℕ → ℝ} {μ α : ℝ}
    (ha : ∀ n : ℕ, 0 < a (n + 1)) (hμ : 0 < μ) :
    (∃ A : ℝ, 0 < A ∧
      Tendsto (fun n : ℕ => a n / (μ ^ n * (n : ℝ) ^ α)) atTop (𝓝 A)) ↔
    (∃ S : ℝ, Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, logRatioRemainder a μ α k)
      atTop (𝓝 S)) := by
  sorry

/-- At the connective constant, convergence of the signed remainders is necessary and sufficient. -/
theorem square_saw_scaling_iff_log_ratio_partial_sums {μ : ℝ}
    (hroot : Tendsto (fun n : ℕ => (sawCount n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 μ)) :
    NienhuisSquareLatticeScaling ↔
    ∃ S : ℝ, Tendsto
      (fun n : ℕ => ∑ k ∈ Finset.range n,
        logRatioRemainder (fun j => (sawCount j : ℝ)) μ (11 / 32) k)
      atTop (𝓝 S) := by
  sorry

/-- Absolute summability of the corrected log ratios suffices for the conjectured scaling. -/
theorem square_saw_scaling_of_log_ratio_summable {μ : ℝ}
    (hroot : Tendsto (fun n : ℕ => (sawCount n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 μ))
    (hrem : Summable (logRatioRemainder (fun j => (sawCount j : ℝ)) μ (11 / 32))) :
    NienhuisSquareLatticeScaling := by
  sorry

/-- An eventual bound by a power of order −1−δ suffices for the conjectured scaling. -/
theorem square_saw_scaling_of_log_ratio_power_bound {μ C δ : ℝ}
    (hroot : Tendsto (fun n : ℕ => (sawCount n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 μ))
    (hδ : 0 < δ)
    (hbound : ∀ᶠ k : ℕ in atTop,
      ‖logRatioRemainder (fun j => (sawCount j : ℝ)) μ (11 / 32) k‖ ≤
        C * ((k : ℝ) + 1) ^ (-1 - δ)) :
    NienhuisSquareLatticeScaling := by
  sorry

end Coelestis.SoftMatter
