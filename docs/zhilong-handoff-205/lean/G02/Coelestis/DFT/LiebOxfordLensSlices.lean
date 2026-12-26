import Coelestis.DFT.CoulombLensIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# DF-07 · The equal-ball overlap volume from its disc slices

Two balls of radius `r` whose centres are a distance `d ≤ 2r` apart overlap in two congruent
caps. The slice of one cap at height `z ∈ [d/2, r]` above its ball centre is a disc of area
`π (r² - z²)`. Integrating the slices gives the lens polynomial that DF-32 takes as input, and
hence the radial Coulomb coefficient `π/d` directly from the slice areas.

Setting: `0 < d`, slices as stated. The identification of the slice integral with the Lebesgue
measure of the intersection of two balls (Fubini) is not formalized here.
Catalogue id: DF-07 (extends DF-32). Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.DFT

open MeasureTheory Set
open scoped Real

/-- Volume of the overlap of two balls of radius `r` at distance `d`, by disc slices. -/
noncomputable def lensSliceVolume (d r : ℝ) : ℝ :=
  2 * ∫ z in (d / 2)..r, π * (r ^ 2 - z ^ 2)

/-- The slice integral is the lens polynomial. -/
theorem lensSliceVolume_eq (d r : ℝ) :
    lensSliceVolume d r = (π / 12) * (4 * r + d) * (2 * r - d) ^ 2 := by
  have hConst : IntervalIntegrable (fun _ : ℝ => r ^ 2) volume (d / 2) r :=
    continuous_const.intervalIntegrable _ _
  have hSq : IntervalIntegrable (fun z : ℝ => z ^ 2) volume (d / 2) r :=
    (continuous_pow 2).intervalIntegrable _ _
  unfold lensSliceVolume
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hConst hSq,
    intervalIntegral.integral_const, integral_pow]
  simp only [smul_eq_mul]
  norm_num
  ring

/-- The inverse-fifth-power radial integral of the slice volume is the Coulomb kernel. -/
theorem lensSliceVolume_radial_integral {d : ℝ} (hd : 0 < d) :
    (∫ r : ℝ in Ioi (d / 2), lensSliceVolume d r / r ^ 5) = π / d := by
  simp_rw [lensSliceVolume_eq]
  exact coulomb_lens_radial_integral hd

end Coelestis.DFT
