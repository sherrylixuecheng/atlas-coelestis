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
  have hSquared : 0 < amplitude ^ 2 := sq_pos_of_ne_zero hAmplitude
  have hTwiceSurface : 0 < 2 * surface := by positivity
  unfold quadrupoleEnergyChange liquidDropFissility
  rw [div_lt_one hTwiceSurface, div_eq_one_iff_eq hTwiceSurface.ne', one_lt_div hTwiceSurface]
  have hPositive :
      0 < (2 / 5 * surface - 1 / 5 * coulomb) * amplitude ^ 2 ↔
        0 < 2 / 5 * surface - 1 / 5 * coulomb :=
    mul_pos_iff_of_pos_right hSquared
  have hNegative :
      (2 / 5 * surface - 1 / 5 * coulomb) * amplitude ^ 2 < 0 ↔
        2 / 5 * surface - 1 / 5 * coulomb < 0 := by
    simpa only [zero_mul] using (mul_lt_mul_iff_of_pos_right hSquared :
      (2 / 5 * surface - 1 / 5 * coulomb) * amplitude ^ 2 < 0 * amplitude ^ 2 ↔
        2 / 5 * surface - 1 / 5 * coulomb < 0)
  rw [hPositive, mul_eq_zero, or_iff_left hSquared.ne', hNegative]
  norm_num
  exact ⟨⟨by intro h; linarith, by intro h; linarith⟩,
    ⟨by intro h; linarith, by intro h; linarith⟩,
    ⟨by intro h; linarith, by intro h; linarith⟩⟩

end Coelestis.NuclearPhysics
