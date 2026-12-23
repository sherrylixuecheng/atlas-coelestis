import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Quadrupolar moment of the Onsager rod kernel (PS-13)

Project the leading slender-rod excluded volume onto P₂ with the uniform
polar-angle density. The resulting negative coefficient gives the sign of
the quadrupolar contribution from excluded volume. Entropic competition,
ordered minimizers and coexistence are outside this calculation.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

/-- The signed second-Legendre moment of the slender-rod excluded-volume kernel. -/
theorem onsager_quadrupole_excluded_volume (L D : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi,
      (2 * L ^ 2 * D * |Real.sin θ|) * (Real.sin θ / 2) *
        ((3 * Real.cos θ ^ 2 - 1) / 2)) = -(Real.pi * L ^ 2 * D) / 16 := by
  sorry

end Coelestis.SoftMatter
