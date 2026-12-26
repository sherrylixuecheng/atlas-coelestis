import Coelestis.MaterialsResponse.FermiDiracBandNeutrality

/-!
# Tests for MR-13 · Degenerate-band neutrality

1. Nonvacuity: two unit point bands and zero doping have a unique neutral Fermi level.
2. Necessity: doping equal to the conduction-band capacity has no solution.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse.Test

open MeasureTheory

/-- Test 1: a two-level intrinsic material. -/
example : ∃! μ : ℝ, bandElectronDensity (Measure.dirac 1) 1 μ -
    bandHoleDensity (Measure.dirac (-1)) 1 μ = 0 := by
  rw [fermiDirac_neutrality_existsUnique_iff (NeZero.ne _) (NeZero.ne _) one_pos]
  simp [Measure.real]

/-- Test 2: the conduction band cannot hold the doping. -/
example : ¬ ∃ μ : ℝ, bandElectronDensity (Measure.dirac 1) 1 μ -
    bandHoleDensity (Measure.dirac (-1)) 1 μ = 1 :=
  fermiDirac_neutrality_no_solution (NeZero.ne _) (NeZero.ne _) (by simp [Measure.real])

end Coelestis.MaterialsResponse.Test
