import Mathlib

/-!
# CD-07 · Exponential bound in a uniformly forbidden half-line region

For a one-dimensional discrete Schrödinger recurrence, suppose the
energy is uniformly separated from all site potentials by at least
r+r⁻¹ with 0<r<1. A solution tending to zero at infinity is bounded
by its boundary value times rⁿ. Compare the absolute solution to the
exponential barrier, and use the discrete maximum principle.
Localization inside the random spectrum needs probabilistic estimates
with no such pointwise separation.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.CondensedMatter

theorem anderson_forbidden_region_exp_decay (V u : ℕ → ℝ) (E r : ℝ)
    (hr : 0 < r) (hr₁ : r < 1)
    (hrec : ∀ n, u (n + 2) + u n = (E - V (n + 1)) * u (n + 1))
    (hgap : ∀ n, r + r⁻¹ ≤ |E - V (n + 1)|)
    (hzero : Tendsto u atTop (𝓝 0)) (n : ℕ) :
    |u n| ≤ |u 0| * r ^ n := by
  sorry

end Coelestis.CondensedMatter
