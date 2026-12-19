import CoelestisStatements.CondensedMatter.GLCriticalWholeLine
import CoelestisStatements.CondensedMatter.GLCriticalGradient
import CoelestisStatements.CondensedMatter.GLPlanarInterfaceIntegral

/-!
# CD-20 · An admissible planar interface with exact whole-line energy

Use symmetric interval exhaustion for the Gibbs integral. The boundary
term tends to zero at the normal end by the uniform bound on A f.
The critical interface yields one and the same positive gradient
integral L for every κ, so its energy is (κ⁻²−2)L.
The critical profile is therefore an admissible trial state for every κ, and on
the supercritical side it gives a strictly negative upper bound on the energy.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology
namespace Coelestis.CondensedMatter

/-- Smooth interfaces with superconducting and normal end conditions.
The boundary decay is stated explicitly, as is the chosen exhaustion. -/
def glInterfaceEnergies (κ : ℝ) : Set ℝ :=
  {E | ∃ f df A dA : ℝ → ℝ,
    (∀ x, HasDerivAt f (df x) x) ∧ (∀ x, HasDerivAt A (dA x) x) ∧
    Continuous df ∧ Continuous dA ∧
    Tendsto f atBot (𝓝 1) ∧ Tendsto f atTop (𝓝 0) ∧
    Tendsto A atBot (𝓝 0) ∧ Tendsto dA atBot (𝓝 0) ∧
    Tendsto dA atTop (𝓝 (1 / Real.sqrt 2)) ∧
    Tendsto (fun x => A x * f x ^ 2) atBot (𝓝 0) ∧
    Tendsto (fun x => A x * f x ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ∫ x in -(n:ℝ)..(n:ℝ),
      glPlanarDensity κ (f x) (df x) (A x) (dA x)) atTop (𝓝 E)}

/-- No profile, gradient integrability or endpoint correction is assumed. -/
theorem gl_exact_whole_line_trial :
    ∃ L : ℝ, 0 < L ∧ ∀ κ : ℝ, ((κ^2)⁻¹ - 2) * L ∈ glInterfaceEnergies κ := by
  sorry

end Coelestis.CondensedMatter
