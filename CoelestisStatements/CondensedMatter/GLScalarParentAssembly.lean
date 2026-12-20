import CoelestisStatements.CondensedMatter.GLPlanarScalarReconstruction
import Mathlib
set_option autoImplicit false
namespace Coelestis.CondensedMatter
theorem gl_scalar_parent_reconstruction (f : ℝ → ℝ) (x : ℝ)
    (hf₀ : 0 < f x) (hf₁ : f x < 1)
    (hf : HasDerivAt f (-(glCriticalPotential (f x) * f x) / Real.sqrt 2) x) :
    HasDerivAt (fun y => glCriticalPotential (f y)) ((1 - f x ^ 2) / Real.sqrt 2) x := by
  exact gl_critical_scalar_reconstruction f x hf₀ hf₁ hf
end Coelestis.CondensedMatter
