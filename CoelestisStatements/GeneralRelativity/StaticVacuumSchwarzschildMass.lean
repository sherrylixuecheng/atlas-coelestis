import GRLab.SSRicci
import GRLab.Birkhoff
import Mathlib.Tactic

/-!
# Static areal vacuum has a unique Schwarzschild mass (GR-41)

The coordinate Ricci tensor computation of GRLab gives the radial vacuum
equation throughout a static areal chart. Applying its interval theorem to
that equation produces the Schwarzschild lapse, with the mass uniquely fixed
by its value at any radius in the interval.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

open GRLab Set Filter
open scoped Topology

/-- The Ricci-flat static areal chart on a nonempty radial interval has a unique Schwarzschild mass. -/
theorem static_areal_ricci_flat_schwarzschild
    {f f₁ f₂ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hD : ∀ r ∈ Ioo a b, HasDerivAt f (f₁ r) r)
    (hD₂ : ∀ r ∈ Ioo a b, HasDerivAt f₁ (f₂ r) r)
    (hF : ∀ r ∈ Ioo a b, f r ≠ 0) (hR : ∀ r ∈ Ioo a b, r ≠ 0)
    (hVac : ∀ x : Fin 4 → ℝ, x 1 ∈ Ioo a b → Real.sin (x 2) ≠ 0 →
      RicciFlatAt (ssMetric f) x) :
    ∃! M : ℝ, ∀ r ∈ Ioo a b, f r = 1 - 2 * M / r := by
  sorry

end Coelestis.GeneralRelativity
