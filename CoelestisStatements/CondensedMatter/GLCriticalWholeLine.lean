import CoelestisStatements.CondensedMatter.GLPlanarScalarReconstruction

/-!
# CD-20 · Whole-line critical planar interface

Use u(s) = exp(−exp s) to resolve both singular endpoints. The physical
coordinate has derivative √2 exp(s)/A(u(s)). Since exp(−2z) ≤ 1/(1+2z)
for z>0, the denominator is at most 2z. The coordinate is therefore
onto the whole real line. Inverting it constructs the critical profile
without assuming a heteroclinic solution. Global minimization away from
criticality is separate.
-/

set_option autoImplicit false
open Set Filter
open scoped Topology
namespace Coelestis.CondensedMatter

noncomputable def glParam (s : ℝ) : ℝ := Real.exp (-Real.exp s)

noncomputable def glClockRate (s : ℝ) : ℝ :=
  Real.sqrt 2 * Real.exp s / glCriticalPotential (glParam s)

/-- A uniform clock bound resolves both ends of the physical line. -/
theorem gl_clock_rate_lower (s : ℝ) : 1/2 ≤ glClockRate s := by
  sorry

/-- The inverse clock exists globally and has the reciprocal derivative. -/
theorem gl_inverse_clock :
    ∃ e : ℝ ≃o ℝ, ∀ x, HasDerivAt (fun t => e t) (glClockRate (e x))⁻¹ x := by
  sorry

/-- Global Bogomolny profile, with a superconducting left end and a normal right end. -/
theorem gl_critical_whole_line :
    ∃ f A : ℝ → ℝ, (∀ x, 0 < f x ∧ f x < 1 ∧ 0 < A x) ∧
      (∀ x, HasDerivAt f (-(A x * f x) / Real.sqrt 2) x) ∧
      (∀ x, HasDerivAt A ((1 - f x ^ 2) / Real.sqrt 2) x) ∧
      Tendsto f atBot (𝓝 1) ∧ Tendsto f atTop (𝓝 0) ∧
      Tendsto A atBot (𝓝 0) ∧ Tendsto (deriv A) atTop (𝓝 (1 / Real.sqrt 2)) ∧
      (∀ x, A x * f x ≤ 2 * Real.sqrt 2) := by
  sorry

end Coelestis.CondensedMatter
