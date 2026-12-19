import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.ZetaValues

/-!
# Scalar Dirichlet parallel-plate Casimir energy (QF-133)

For a massless scalar at zero temperature, take the relative-determinant energy
per area for two infinite Dirichlet plates at separation `a > 0` from
Strohmaier (2024, Section 1), in units with `ℏ = c = 1`. The logarithm
expands into a series whose integrated absolute moments are summable. The
Gamma integral evaluates each moment and Euler's sum for ζ(4) gives the energy.
Differentiating this energy with respect to separation gives the attractive pressure.

The relative spectral formula is an input. The construction of the continuum
field, electromagnetic boundary conditions, and equivalence to other
regularizations are outside this result.
-/

open MeasureTheory Set

namespace Coelestis.QuantumFieldTheory

set_option autoImplicit false

/-- Scalar interaction energy per area from the supplied relative determinant. -/
noncomputable def dirichletPlateEnergy (a : ℝ) : ℝ :=
  (∫ k : ℝ in Ioi 0, k ^ 2 * Real.log (1 - Real.exp (-(2 * a * k)))) /
    (4 * Real.pi ^ 2)

/-- The supplied interaction integral is `-π²/(1440 a³)` for positive separation. -/
theorem dirichlet_plate_energy (a : ℝ) (ha : 0 < a) :
    dirichletPlateEnergy a = -Real.pi ^ 2 / (1440 * a ^ 3) := by
  sorry

/-- The pressure, the negative separation derivative of the energy per area,
is `-π²/(480 a⁴)` and is strictly attractive. -/
theorem dirichlet_plate_pressure (a : ℝ) (ha : 0 < a) :
    -deriv dirichletPlateEnergy a = -Real.pi ^ 2 / (480 * a ^ 4) ∧
      -deriv dirichletPlateEnergy a < 0 := by
  sorry

end Coelestis.QuantumFieldTheory
