import Coelestis.CondensedMatter.HaldaneDiracFiniteRadiusInteger

open Filter MeasureTheory Set intervalIntegral
open scoped Topology
namespace Coelestis.CondensedMatter

/-- A concrete opposite-mass pair satisfies the required gap assumptions. -/
example :
    Tendsto
      (fun R : ℝ =>
        (∫ r in (0 : ℝ)..R, diracConeRadialBerry (1 : ℝ) r) -
          (∫ r in (0 : ℝ)..R, diracConeRadialBerry (-1 : ℝ) r))
      atTop (𝓝 (1 : ℝ)) := by
  apply haldane_finite_radius_dirac_integer
  · norm_num
  · norm_num

/-- The assembly is genuinely oriented: reversing the valley order changes the
integer sign, by the same finite-radius limit and subtraction. -/
example :
    Tendsto
      (fun R : ℝ =>
        (∫ r in (0 : ℝ)..R, diracConeRadialBerry (-1 : ℝ) r) -
          (∫ r in (0 : ℝ)..R, diracConeRadialBerry (1 : ℝ) r))
      atTop (𝓝 (-1 : ℝ)) := by
  have h := dirac_two_valley_half_flux_limit (-1 : ℝ) 1 (by norm_num) (by norm_num)
  have hv := dirac_two_valley_opposite_mass_half_flux (1 : ℝ) (-1 : ℝ) (by norm_num) (by norm_num)
  have hv' : (-1 : ℝ) / (2 * |(-1 : ℝ)|) - (1 : ℝ) / (2 * |(1 : ℝ)|) = -1 := by
    norm_num
  rw [hv'] at h
  exact h

end Coelestis.CondensedMatter

open Coelestis.CondensedMatter Filter Matrix
open scoped Topology

-- Unequal opposite masses 2 and -5 still give the integer 1.
example :
    Tendsto
      (fun R : ℝ =>
        (∫ r in (0 : ℝ)..R, diracConeRadialBerry (2 : ℝ) r) -
          (∫ r in (0 : ℝ)..R, diracConeRadialBerry (-5 : ℝ) r))
      atTop (𝓝 (1 : ℝ)) :=
  haldane_finite_radius_dirac_integer 2 (-5) (by norm_num) (by norm_num)
