import Mathlib

/-!
# EL-44 · Long-track angular phase matching

For a track of duration 2T, EL-55 gives the squared normalized amplitude
sinc²((ω − k u)T), where u = cos θ and k is wave number times speed.
With λ = kT, p = ω/k, the even kernel is sinc²((u−p)λ).
Reuse SP-05's exact mass π. Dilation and dominated convergence give a
unit point mass, including the threshold where the transverse weight
vanishes. The Maxwell radiation prefactor is not assumed to follow from this.
-/

set_option autoImplicit false
open MeasureTheory Filter Real
open scoped Topology
namespace Coelestis.Electromagnetism

/-- Weak convergence tested against a bounded continuous angular weight. -/
theorem cherenkov_long_track (p : ℝ) (w : ℝ → ℝ) (hw : Continuous w)
    {M : ℝ} (hm : ∀ u, |w u| ≤ M) :
    Tendsto (fun L : ℝ => L / π * ∫ u : ℝ, sinc ((u - p) * L) ^ 2 * w u)
      atTop (𝓝 (w p)) := by
  sorry

/-- The angular interval is encoded by extending 1−u² by zero. At or
below threshold (p ≥ 1) the limit is zero, without an endpoint mass term. -/
theorem cherenkov_transverse_limit (p : ℝ) :
    Tendsto (fun L : ℝ => L / π * ∫ u : ℝ, sinc ((u - p) * L) ^ 2 * max 0 (1 - u ^ 2))
      atTop (𝓝 (max 0 (1 - p ^ 2))) := by
  sorry

end Coelestis.Electromagnetism
