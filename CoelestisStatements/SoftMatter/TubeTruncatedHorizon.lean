import Mathlib

/-!
# PS-11 · Finite-horizon construction of the fixed-tube exit mean

At each transient site a symmetric step is chosen with probabilities 1/2
and 1/2 and incurs mean holding time δ ≥ 0. The accumulated mean holding
time when stopped at an end or at a prescribed step horizon is evaluated
by backwards conditioning. The finite-horizon values increase, and the
quadratic solution bounds them. We take the limit in the first-step equation
and apply discrete Poisson uniqueness. Independent renewal cycles and
the physical Rouse law are outside this construction.
-/

set_option autoImplicit false
namespace Coelestis.SoftMatter

open Filter
open scoped Topology

/-- Accumulated mean time with the number of steps capped at the horizon. -/
noncomputable def tubeTruncatedMean (m : ℕ) (δ : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, i =>
      if 0 < i ∧ i < m then
        δ + (tubeTruncatedMean m δ n (i - 1) + tubeTruncatedMean m δ n (i + 1)) / 2
      else 0

/-- The limit of finite-horizon conditioning is the uncapped Poisson mean. -/
theorem tube_truncatedMean_tendsto (m : ℕ) (hm : 0 < m) (δ : ℝ) (hδ : 0 ≤ δ)
    (i : ℕ) (hi : i ≤ m) :
    Tendsto (fun n => tubeTruncatedMean m δ n i) atTop
      (𝓝 (δ * (i : ℝ) * ((m : ℝ) - i))) := by
  sorry

end Coelestis.SoftMatter
