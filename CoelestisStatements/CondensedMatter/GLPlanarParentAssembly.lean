import CoelestisStatements.CondensedMatter.GLPlanarFirstIntegral
import CoelestisStatements.CondensedMatter.GLPlanarInfimumAttainmentBridge
import Mathlib
set_option autoImplicit false
open Filter
open scoped Topology
namespace Coelestis.CondensedMatter
theorem gl_planar_parent_assembly (f A : ℝ → ℝ) (hp : ∀ x, 0 < f x)
    (hf : ∀ x, HasDerivAt f (-(A x * f x) / Real.sqrt 2) x)
    (hA : ∀ x, HasDerivAt A ((1 - f x ^ 2) / Real.sqrt 2) x)
    (hfEnd : Tendsto f atBot (𝓝 1)) (hAEnd : Tendsto A atBot (𝓝 0)) (s t x : ℝ) :
    (A s ^ 2 - f s ^ 2 + 2 * Real.log (f s) = A t ^ 2 - f t ^ 2 + 2 * Real.log (f t)) ∧
    (A x ^ 2 - f x ^ 2 + 2 * Real.log (f x) = -1) := by
  exact ⟨gl_planar_critical_first_integral f A hp hf hA s t,
    gl_planar_first_integral_at_superconducting_endpoint f A hp hf hA hfEnd hAEnd x⟩
theorem gl_planar_parent_infimum_attained : _ := by
  exact gl_planar_infimum_attained_of_minimizer
end Coelestis.CondensedMatter
