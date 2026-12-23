import Mathlib

/-!
# QF-25 · Longitudinal mode counting in a finite periodic box

In length L, positive longitudinal momenta are spaced by 2π/L. The
constant-field crossing window of width b t therefore contains
floor(bLt/(2π)) positive modes. The scaled count has a uniform O(1/t)
error and converges to the longitudinal density. For independent modes
with a fixed transverse occupation, the log-persistence limit follows.
The Dirac-mode occupation and the simultaneous transverse-box limit
remain separate.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- Positive longitudinal momentum indices in the crossing window. -/
noncomputable def schwingerLongitudinalBins (b L t : ℝ) : Finset ℕ :=
  Finset.Ioc 0 ⌊b * L / (2 * Real.pi) * t⌋₊

/-- A positive index is included exactly when its allowed momentum is
below the end of the crossing window. -/
theorem schwinger_longitudinal_mem (b L t : ℝ) (hb : 0 < b) (hL : 0 < L) (ht : 0 ≤ t)
    (k : ℕ) :
    k ∈ schwingerLongitudinalBins b L t ↔ 0 < k ∧ 2 * Real.pi * (k : ℝ) / L ≤ b * t := by
  sorry

/-- The normalized finite-box count is within one mode per time of its limit. -/
theorem schwinger_longitudinal_count_error (b L t : ℝ)
    (hb : 0 < b) (hL : 0 < L) (ht : 0 < t) :
    |((schwingerLongitudinalBins b L t).card : ℝ) / t - b * L / (2 * Real.pi)| ≤ t⁻¹ := by
  sorry

/-- The longitudinal box density per unit time. -/
theorem schwinger_longitudinal_count_limit (b L : ℝ) (hb : 0 < b) (hL : 0 < L) :
    Tendsto (fun t : ℝ => ((schwingerLongitudinalBins b L t).card : ℝ) / t)
      atTop (𝓝 (b * L / (2 * Real.pi))) := by
  sorry

/-- Independent pairs in one transverse channel have the predicted
longitudinal contribution to the normalized log vacuum-decay density. -/
theorem schwinger_longitudinal_log_rate (b L p : ℝ) (hb : 0 < b) (hL : 0 < L) :
    Tendsto (fun t : ℝ => -Real.log ((1 - p) ^ (schwingerLongitudinalBins b L t).card) / t)
      atTop (𝓝 ((b * L / (2 * Real.pi)) * (-Real.log (1 - p)))) := by
  sorry

end Coelestis.QuantumFieldTheory
