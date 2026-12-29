import CoelestisStatements.CondensedMatter.GLSurfaceEnergySign
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Whole-line L² control of critical Ginzburg–Landau defects (CD-106)

In the smooth planar interface class used by `glInterfaceEnergies`, the
critical Gibbs energy equals the sum of the squared whole-line L² norms of
the two first-order Bogomolny defects. The interval square identity and the
vanishing endpoint correction imply global integrability of the squares,
which is not an input. Since the critical infimum is zero, both defects
converge strongly to zero in L² along every minimizing sequence.

The estimates concern the two defects and do not assert convergence or
compactness of the profiles.
-/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.CondensedMatter

/-- The magnetic first-order defect in the critical planar convention. -/
noncomputable def glCriticalMagneticDefect (f dA : ℝ → ℝ) (x : ℝ) : ℝ :=
  dA x - (1 - f x ^ 2) / Real.sqrt 2

/-- The order-parameter first-order defect in the critical planar convention. -/
noncomputable def glCriticalGradientDefect (f df A : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.sqrt 2 * df x + A x * f x

/-- The witnesses defining an admissible critical whole-line interface energy,
with the actual profile and its derivatives retained. -/
structure GLCriticalInterfaceWithEnergy (f df A dA : ℝ → ℝ) (E : ℝ) : Prop where
  field_deriv : ∀ x, HasDerivAt f (df x) x
  potential_deriv : ∀ x, HasDerivAt A (dA x) x
  field_deriv_continuous : Continuous df
  potential_deriv_continuous : Continuous dA
  field_left : Tendsto f atBot (𝓝 1)
  field_right : Tendsto f atTop (𝓝 0)
  potential_left : Tendsto A atBot (𝓝 0)
  magnetic_left : Tendsto dA atBot (𝓝 0)
  magnetic_right : Tendsto dA atTop (𝓝 (1 / Real.sqrt 2))
  correction_left : Tendsto (fun x => A x * f x ^ 2) atBot (𝓝 0)
  correction_right : Tendsto (fun x => A x * f x ^ 2) atTop (𝓝 0)
  energy_limit : Tendsto (fun n : ℕ => ∫ x in -(n : ℝ)..(n : ℝ),
    glPlanarDensity (1 / Real.sqrt 2) (f x) (df x) (A x) (dA x)) atTop (𝓝 E)

/-- Both defects are square-integrable and their squared L² norms sum to the
critical whole-line energy. -/
theorem gl_critical_interface_defect_energy
    (f df A dA : ℝ → ℝ) (E : ℝ) (h : GLCriticalInterfaceWithEnergy f df A dA E) :
    MemLp (glCriticalMagneticDefect f dA) 2 volume ∧
    MemLp (glCriticalGradientDefect f df A) 2 volume ∧
    lpNorm (glCriticalMagneticDefect f dA) 2 volume ^ 2 +
      lpNorm (glCriticalGradientDefect f df A) 2 volume ^ 2 = E := by
  sorry

/-- Actual profiles along a minimizing sequence have first-order defects
converging strongly to zero in whole-line L². -/
theorem gl_critical_minimizing_sequence_defects_tendsto_zero
    (f df A dA : ℕ → ℝ → ℝ) (E : ℕ → ℝ)
    (hProfiles : ∀ n, GLCriticalInterfaceWithEnergy (f n) (df n) (A n) (dA n) (E n))
    (hMin : Tendsto E atTop (𝓝 (sInf (glInterfaceEnergies (1 / Real.sqrt 2))))) :
    Tendsto (fun n => lpNorm (glCriticalMagneticDefect (f n) (dA n)) 2 volume) atTop (𝓝 0) ∧
    Tendsto (fun n => lpNorm (glCriticalGradientDefect (f n) (df n) (A n)) 2 volume) atTop (𝓝 0) := by
  sorry

end Coelestis.CondensedMatter
