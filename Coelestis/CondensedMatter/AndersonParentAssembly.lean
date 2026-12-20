import Coelestis.CondensedMatter.AndersonForbiddenRegionDecay
set_option autoImplicit false
open Filter
open scoped Topology
namespace Coelestis.CondensedMatter
/-- Human reference: Anderson, Phys. Rev. 109 (1958), 1492,
https://doi.org/10.1103/PhysRev.109.1492.  This parent assembly is the
deterministic uniformly forbidden-region barrier estimate; probabilistic
localization inside the spectrum is outside scope. -/
theorem anderson_parent_forbidden_decay (V u : ℕ → ℝ) (E r : ℝ)
    (hr : 0 < r) (hr₁ : r < 1)
    (hrec : ∀ n, u (n + 2) + u n = (E - V (n + 1)) * u (n + 1))
    (hgap : ∀ n, r + r⁻¹ ≤ |E - V (n + 1)|)
    (hzero : Tendsto u atTop (𝓝 0)) (n : ℕ) :
    |u n| ≤ |u 0| * r ^ n :=
  anderson_forbidden_region_exp_decay V u E r hr hr₁ hrec hgap hzero n
end Coelestis.CondensedMatter
