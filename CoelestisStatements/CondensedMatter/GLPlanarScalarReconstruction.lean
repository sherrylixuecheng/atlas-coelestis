import Mathlib

/-!
# CD-20 · Reconstruction from the scalar critical profile

Inside the interface, where the amplitude is between zero and one,
the radicand of the first integral is strictly positive. A solution
of the scalar equation reconstructs both first-order equations
pointwise. The scalar trajectory and its end behaviour on the
whole line still require construction.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

noncomputable def glCriticalPotential (u : ℝ) : ℝ :=
  Real.sqrt (u ^ 2 - 1 - 2 * Real.log u)

theorem gl_critical_potential_pos {u : ℝ} (hu : 0 < u) (hu₁ : u < 1) :
    0 < glCriticalPotential u := by
  sorry

theorem gl_critical_scalar_reconstruction (f : ℝ → ℝ) (x : ℝ)
    (hf₀ : 0 < f x) (hf₁ : f x < 1)
    (hf : HasDerivAt f (-(glCriticalPotential (f x) * f x) / Real.sqrt 2) x) :
    HasDerivAt (fun y => glCriticalPotential (f y)) ((1 - f x ^ 2) / Real.sqrt 2) x := by
  sorry

end Coelestis.CondensedMatter
