import CoelestisStatements.CondensedMatter.LandauContinuumBoostShell
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Nonzero axial response and the exact signed forward/backward Fermi radii. -/

set_option autoImplicit false

noncomputable section

namespace Coelestis.CondensedMatter

/-- The raw kernel r·x is the first Cartesian coordinate, and hence probes
the odd directional redistribution even when the total occupation is conserved. -/
example : HasDerivAt (landauContinuumOccupationChange 3 1 (fun _ r x => r * x)) 1 0 := by
  have h := landau_continuum_occupation_derivative 3 1 (fun _ r x => r * x)
    (by norm_num) (by norm_num) (by fun_prop)
  have hAverage : fermiSurfaceAverage (fun x => (3 : ℝ) * x * (1 ^ 2 * (1 * x))) = 1 := by
    have hEq : (fun x : ℝ => 3 * x * (1 ^ 2 * (1 * x))) = fun x => 3 * x ^ 2 := by
      funext x
      ring
    rw [hEq, fermiSurfaceAverage, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  rw [hAverage] at h
  exact h

/-- A positive translation adds radial width in the forward direction and removes
the same width in the backward direction. -/
example : landauBoostRadius 1 2 1 (1 / 2) = 5 / 2 ∧
    landauBoostRadius 1 2 (-1) (1 / 2) = 3 / 2 := by
  have hS : Real.sqrt (4 : ℝ) = 2 := by
    convert Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num) using 1 <;> norm_num
  norm_num [landauBoostRadius, hS]

end Coelestis.CondensedMatter
