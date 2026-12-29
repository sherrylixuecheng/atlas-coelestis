import CoelestisStatements.CondensedMatter.GLCriticalInterfaceTranslation

/-!
# CD-20 · Superconducting-side tails of the positive critical planar interface

The critical first integral expresses the squared magnetic potential
in terms of the positive order parameter. Integrating its derivative
between that parameter and one bounds the first integral by two
quadratic expressions in the order-parameter defect. The bounds give
the limiting ratio of magnetic potential to defect, and the first-order
equation gives the logarithmic growth rate of the defect.

The result uses the positive critical Bogomolny profile and its
superconducting endpoint normalization. It does not fix a translated
tail amplitude or treat noncritical and multidimensional profiles.
Catalogue id: CD-20. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.CondensedMatter

/-- Quadratic bounds for the superconducting endpoint potential. -/
theorem gl_critical_superconducting_potential_bounds (u : ℝ) (hu₀ : 0 < u) (hu₁ : u < 1) :
    2 * (1 - u) ^ 2 ≤ u ^ 2 - 1 - 2 * Real.log u ∧
      u ^ 2 - 1 - 2 * Real.log u ≤ ((1 + u) / u) * (1 - u) ^ 2 := by
  sorry

/-- The magnetic-potential to amplitude-defect ratio tends to √2,
and the logarithmic defect growth rate tends to one. -/
theorem gl_critical_superconducting_tail_limits (f A : ℝ → ℝ)
    (h : glPositiveCriticalProfile f A) :
    (∀ x, Real.sqrt 2 ≤ A x / (1 - f x) ∧
      A x / (1 - f x) ≤ Real.sqrt ((1 + f x) / f x)) ∧
    Tendsto (fun x => A x / (1 - f x)) atBot (𝓝 (Real.sqrt 2)) ∧
    Tendsto (fun x => deriv (fun t => Real.log (1 - f t)) x) atBot (𝓝 1) := by
  sorry

end Coelestis.CondensedMatter
