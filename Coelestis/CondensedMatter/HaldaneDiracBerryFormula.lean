import Coelestis.CondensedMatter.HaldaneDiracConeFlux

/-!
# CD-14 · Explicit two-band Dirac Berry curvature

For the radial two-band Hamiltonian h(q) = (q₁,q₂,m), the lower-band
Berry-curvature density is the standard triple-product expression
m/(2(m²+|q|²)^(3/2)).  In polar coordinates its disk integral is exactly
the radial Dirac flux already evaluated in `HaldaneDiracConeFlux`.
-/

set_option autoImplicit false

open Filter
open Topology

namespace Coelestis.CondensedMatter

noncomputable def diracTwoBandBerryCurvature (m q₁ q₂ : ℝ) : ℝ :=
  m / (2 * (Real.sqrt (m ^ 2 + q₁ ^ 2 + q₂ ^ 2)) ^ 3)

noncomputable def diracTwoBandRadialDensity (m r : ℝ) : ℝ :=
  r * diracTwoBandBerryCurvature m r 0

 theorem dirac_two_band_radial_density_eq (m r : ℝ) :
    diracTwoBandRadialDensity m r = diracConeRadialBerry m r := by
  simp [diracTwoBandRadialDensity, diracTwoBandBerryCurvature,
    diracConeRadialBerry]
  ring

 theorem dirac_two_band_disk_flux_formula (m R : ℝ) (hm : m ≠ 0) :
    (∫ r in (0 : ℝ)..R, diracTwoBandRadialDensity m r) =
      m / (2 * |m|) - m / (2 * Real.sqrt (m ^ 2 + R ^ 2)) := by
  rw [show (fun r : ℝ => diracTwoBandRadialDensity m r) =
      (fun r : ℝ => diracConeRadialBerry m r) by
        funext r
        exact dirac_two_band_radial_density_eq m r]
  exact dirac_cone_disk_flux m R hm

 theorem dirac_two_band_half_flux_limit (m : ℝ) (hm : m ≠ 0) :
    Tendsto (fun R : ℝ => ∫ r in (0 : ℝ)..R, diracTwoBandRadialDensity m r)
      atTop (𝓝 (m / (2 * |m|))) := by
  rw [show (fun r : ℝ => diracTwoBandRadialDensity m r) =
      (fun r : ℝ => diracConeRadialBerry m r) by
        funext r
        exact dirac_two_band_radial_density_eq m r]
  exact dirac_cone_total_flux m hm

end Coelestis.CondensedMatter
