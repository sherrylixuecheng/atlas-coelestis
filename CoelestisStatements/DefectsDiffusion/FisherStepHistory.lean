import CoelestisStatements.DefectsDiffusion.DiffusionSolutions
import Mathlib

/-!
# DD-09 · Exact half-space memory for a stepwise wall history

At an observation time strictly after a specified finite set of wall
jumps, superpose delayed complementary Gaussian profiles, one per
jump. This field satisfies the heat equation and its boundary value
is the sum of jump amplitudes. Its outward Fick flux weights each jump
by the inverse square root of its elapsed time. This derives a memory
law for piecewise constant boundary data between jumps. A continuous
history and the coupled longitudinal grain-boundary evolution remain
separate.
-/

set_option autoImplicit false
namespace Coelestis.DefectsDiffusion

/-- Bulk response to the jumps that have occurred before the observation time. -/
noncomputable def fisherStepBulk {ι : Type*} (active : Finset ι)
    (D : ℝ) (time jump : ι → ℝ) (t x : ℝ) : ℝ :=
  ∑ i ∈ active, diffusionCoupleProfile (2 * jump i) 0 D (t - time i) x

/-- The delayed superposition satisfies the bulk heat equation between jumps. -/
theorem fisher_step_heat {ι : Type*} (active : Finset ι) (D t x : ℝ)
    (time jump : ι → ℝ) (hD : 0 < D) (ht : ∀ i ∈ active, time i < t) :
    HasDerivAt (fun s => fisherStepBulk active D time jump s x)
      (D * deriv (deriv (fisherStepBulk active D time jump t)) x) t := by
  sorry

/-- Wall concentration and one-face flux for a finite step history. -/
theorem fisher_step_wall_flux {ι : Type*} (active : Finset ι) (D t : ℝ)
    (time jump : ι → ℝ) (hD : 0 < D) (ht : ∀ i ∈ active, time i < t) :
    fisherStepBulk active D time jump t 0 = ∑ i ∈ active, jump i ∧
      -D * deriv (fisherStepBulk active D time jump t) 0 =
        ∑ i ∈ active, D * jump i / (Real.sqrt Real.pi * Real.sqrt (D * (t - time i))) := by
  sorry

end Coelestis.DefectsDiffusion
