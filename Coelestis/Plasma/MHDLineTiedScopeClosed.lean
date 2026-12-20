import Coelestis.Plasma.MHDLineTiedCoercivity
import Coelestis.Plasma.MHDLineTiedEnergyCriterion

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
