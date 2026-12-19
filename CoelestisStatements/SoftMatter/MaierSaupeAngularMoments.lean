import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Continuum Maier–Saupe orientational moments (PS-14)

For isotropic orientations the cosine of the polar angle is uniform on
[−1,1]. Integrating P₂ and its powers yields mean zero, variance 1/5 and
third central moment 2/35. These are the isotropic cumulants used in the
small-order expansion. Global coexistence and the transition jump are
outside this calculation.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

/-- The first three isotropic orientational moments of P₂. -/
theorem maierSaupe_isotropic_moments :
    let p := fun x : ℝ => (3 * x ^ 2 - 1) / 2
    (∫ x in (-1 : ℝ)..1, p x / 2) = 0 ∧
    (∫ x in (-1 : ℝ)..1, p x ^ 2 / 2) = 1 / 5 ∧
    (∫ x in (-1 : ℝ)..1, p x ^ 3 / 2) = 2 / 35 := by
  sorry

end Coelestis.SoftMatter
