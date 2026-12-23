import Coelestis.Plasma.MHDLineTiedCoercivity
import Coelestis.Plasma.MHDLineTiedEnergyCriterion

/-!
# PL-79 · Scope-closed line-tied scalar energy criterion and coercivity

On an interval `[0, L]` with `L > 0`, the tension `T` is continuous and
bounded below by `T₀ > 0` on the interval. The displacement `u` has a
continuous derivative `du` everywhere and is pinned at the left end,
`u 0 = 0`. The quadratic-form hypothesis `hQ` states that
`∫₀ᴸ T (v')² ≥ 0` for every smooth `v` fixed at both ends. The conclusion is
pointwise nonnegative tension on `[0, L]`, nonnegative energy
`∫₀ᴸ T (du)²`, and the coercive bound
`T₀ ∫₀ᴸ u² ≤ L² ∫₀ᴸ T (du)²`.

Proof sketch: `mhd_line_tied_energy_iff_tension` turns `hQ` into pointwise
nonnegative tension; the energy is then an integral of a nonnegative
integrand; `mhd_line_tied_coercivity` gives the coercive bound.

No ideal-MHD PDE, force-operator domain, pressure or current-driven terms,
multidimensional domain, spectral completeness, or general energy-principle
iff theorem is asserted. Catalogue: PL-79 (proposition PL-79.1), independent
scope-closed child of PL-10.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Set
open scoped ContDiff

/-- Scope-closed scalar line-tied energy criterion and coercive bound. -/
theorem mhd_line_tied_scope_closed_energy_criterion (L T₀ : ℝ)
    (hL : 0 < L) (hT₀ : 0 < T₀) (T : ℝ → ℝ) (hT : Continuous T)
    (hTmin : ∀ x ∈ Icc 0 L, T₀ ≤ T x)
    (u du : ℝ → ℝ) (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : Continuous du) (h0 : u 0 = 0)
    (hQ : ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v → v 0 = 0 → v L = 0 →
      0 ≤ ∫ s in (0 : ℝ)..L, T s * deriv v s ^ 2) :
    (∀ x ∈ Icc 0 L, 0 ≤ T x) ∧
      0 ≤ ∫ x in (0 : ℝ)..L, T x * du x ^ 2 ∧
      T₀ * (∫ x in (0 : ℝ)..L, u x ^ 2) ≤
        L ^ 2 * ∫ x in (0 : ℝ)..L, T x * du x ^ 2 := by
  have hPoint := (mhd_line_tied_energy_iff_tension L hL T hT).mp hQ
  have hEnergy : 0 ≤ ∫ x in (0 : ℝ)..L, T x * du x ^ 2 :=
    intervalIntegral.integral_nonneg hL.le
      (fun x hx => mul_nonneg (hPoint x hx) (sq_nonneg _))
  have hCoercive := mhd_line_tied_coercivity L T₀ hL hT₀ u du T hu hdu hT h0 hTmin
  exact ⟨hPoint, hEnergy, hCoercive⟩

end Coelestis.Plasma
