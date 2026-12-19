import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Isotropic angular mean of the Onsager rod kernel (PS-26)

The supplied leading slender-rod excluded volume is 2 L² D |sin θ|. For a
uniform relative director orientation the normalized polar angle density on
[0,π] is sin θ / 2. On this interval sin θ is nonnegative. Integrating their
product gives π L² D / 2. This calculation neither derives the excluded volume
from rod geometry nor establishes coexistence or the order of the transition.
-/

set_option autoImplicit false

open scoped Interval

namespace Coelestis.SoftMatter

/-- The isotropic average of the supplied leading-order excluded volume. -/
theorem onsager_isotropic_excluded_volume (L D : ℝ) :
    (∫ x in (0 : ℝ)..Real.pi, (2 * L ^ 2 * D * |Real.sin x|) * (Real.sin x / 2)) =
      Real.pi * L ^ 2 * D / 2 := by
  sorry

end Coelestis.SoftMatter
