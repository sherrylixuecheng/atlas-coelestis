import CoelestisStatements.CondensedMatter.AndersonForbiddenRegionDecay
import Mathlib
set_option autoImplicit false
open Filter
open scoped Topology
namespace Coelestis.CondensedMatter
theorem anderson_parent_forbidden_decay (V u : ℕ → ℝ) (E r : ℝ)
    (hr : 0 < r) (hr₁ : r < 1)
    (hrec : ∀ n, u (n + 2) + u n = (E - V (n + 1)) * u (n + 1))
    (hgap : ∀ n, r + r⁻¹ ≤ |E - V (n + 1)|)
    (hzero : Tendsto u atTop (𝓝 0)) (n : ℕ) :
    |u n| ≤ |u 0| * r ^ n := by
  exact anderson_forbidden_region_exp_decay V u E r hr hr₁ hrec hgap hzero n
end Coelestis.CondensedMatter
