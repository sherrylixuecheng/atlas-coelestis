import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bohr–Wheeler quadrupole threshold (NP-16)

For a uniformly charged incompressible liquid drop, use the quadratic approximation to
the energy change at fixed volume in one quadrupole mode. Its surface and Coulomb
contributions are `2 E_S α² / 5` and `-E_C α² / 5`, respectively. The model takes
these coefficients as input. With positive spherical surface energy, factoring out
the squared nonzero amplitude reduces the sign test to the fissility threshold.
A zero quadratic term leaves higher-order stability unresolved. The model excludes
finite-deformation saddle points, shell corrections and fission dynamics.
-/

namespace Coelestis.NuclearPhysics

/-- The sum of the assumed surface and Coulomb energy changes to second order. -/
noncomputable def quadrupoleEnergyChange (surface coulomb amplitude : ℝ) : ℝ :=
  (2 / 5 * surface - 1 / 5 * coulomb) * amplitude ^ 2

/-- Fissility as the ratio of spherical Coulomb energy to twice the surface energy. -/
noncomputable def liquidDropFissility (surface coulomb : ℝ) : ℝ :=
  coulomb / (2 * surface)

/-- The quadratic response is positive below unit fissility, zero at unit
fissility and negative above it. -/
theorem bohr_wheeler_quadrupole_threshold
    {surface coulomb amplitude : ℝ} (hSurface : 0 < surface)
    (hAmplitude : amplitude ≠ 0) :
    (0 < quadrupoleEnergyChange surface coulomb amplitude ↔
      liquidDropFissility surface coulomb < 1) ∧
    (quadrupoleEnergyChange surface coulomb amplitude = 0 ↔
      liquidDropFissility surface coulomb = 1) ∧
    (quadrupoleEnergyChange surface coulomb amplitude < 0 ↔
      1 < liquidDropFissility surface coulomb) := by
  sorry

end Coelestis.NuclearPhysics
