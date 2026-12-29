import CoelestisStatements.CondensedMatter.GLCriticalWholeLine
import CoelestisStatements.CondensedMatter.GLPlanarFirstIntegral

/-!
# CD-20 · Translation uniqueness on the positive critical planar branch

The order parameter stays in (0,1) and the magnetic potential is positive.
Both fields obey the critical Bogomolny equations on the real line, with the
superconducting left endpoint (1,0). The first integral fixes the magnetic
potential as a function of the order parameter. In the existing global
clock coordinate, each admissible trajectory has unit speed, with one
free parameter corresponding to spatial translation.

This covers the positive critical branch. Noncritical minimizers and the
three-dimensional Ginzburg–Landau functional are separate problems.
Catalogue id: CD-20. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.CondensedMatter

/-- Positive critical planar Bogomolny profiles normalized at the
superconducting left endpoint. -/
def glPositiveCriticalProfile (f A : ℝ → ℝ) : Prop :=
  (∀ x, 0 < f x ∧ f x < 1 ∧ 0 < A x) ∧
    (∀ x, HasDerivAt f (-(A x * f x) / Real.sqrt 2) x) ∧
    (∀ x, HasDerivAt A ((1 - f x ^ 2) / Real.sqrt 2) x) ∧
    Tendsto f atBot (𝓝 1) ∧ Tendsto A atBot (𝓝 0)

/-- Any two positive critical planar profiles differ by exactly one
translation, with the same translation for the amplitude and potential. -/
theorem gl_critical_profile_translate_unique (f A g B : ℝ → ℝ)
    (hf : glPositiveCriticalProfile f A) (hg : glPositiveCriticalProfile g B) :
    ∃! shift : ℝ, ∀ x : ℝ, f x = g (x + shift) ∧ A x = B (x + shift) := by
  sorry

end Coelestis.CondensedMatter
