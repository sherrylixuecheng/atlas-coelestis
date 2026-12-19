import Mathlib

/-!
# CD-14 · Half-integer Berry flux of a massive Dirac cone

For the isotropic massive Dirac cone, the radial Berry curvature
density includes the polar factor r and uses the convention in
which positive mass yields positive flux. The angular 2π factor
cancels the Chern normalization. Integrating the radial density over
a disk gives half the signed mass times the finite-radius correction,
and its limit is half the sign of the mass. Relating each valley
model to the lattice Berry integral is separate.
-/

set_option autoImplicit false
open Filter MeasureTheory Set intervalIntegral
open scoped Topology

namespace Coelestis.CondensedMatter

noncomputable def diracConeRadialBerry (m r : ℝ) : ℝ :=
  m * r / (2 * (Real.sqrt (m ^ 2 + r ^ 2)) ^ 3)

theorem dirac_cone_disk_flux (m R : ℝ) (hm : m ≠ 0) :
    (∫ r in (0 : ℝ)..R, diracConeRadialBerry m r) =
      m / (2 * |m|) - m / (2 * Real.sqrt (m ^ 2 + R ^ 2)) := by
  sorry
theorem dirac_cone_total_flux (m : ℝ) (hm : m ≠ 0) :
    Tendsto (fun R : ℝ => ∫ r in (0 : ℝ)..R, diracConeRadialBerry m r)
      atTop (𝓝 (m / (2 * |m|))) := by
  sorry
end Coelestis.CondensedMatter
