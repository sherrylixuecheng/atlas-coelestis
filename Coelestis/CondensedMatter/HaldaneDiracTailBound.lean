import Coelestis.CondensedMatter.HaldaneDiracBerryFormula

/-!
# CD-14 · Explicit Dirac-disk tail

The complementary tail of a massive Dirac cone is not an arbitrary remainder.
The closed disk formula identifies it exactly with the finite-radius correction
`|m|/(2 sqrt(m^2 + R^2))`.  This is the analytic tail estimate used when the
valley disks are inserted into a lattice Berry-flux partition.
-/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.CondensedMatter

/-- Exact absolute tail after truncating the radial massive-Dirac flux at radius `R`. -/
theorem dirac_two_band_disk_tail_eq (m R : ℝ) (hm : m ≠ 0) :
    |(∫ r in (0 : ℝ)..R, diracTwoBandRadialDensity m r) - m / (2 * |m|)| =
      |m| / (2 * Real.sqrt (m ^ 2 + R ^ 2)) := by
  rw [dirac_two_band_disk_flux_formula m R hm]
  have hs : 0 ≤ Real.sqrt (m ^ 2 + R ^ 2) := Real.sqrt_nonneg _
  have hden : 0 ≤ 2 * Real.sqrt (m ^ 2 + R ^ 2) := by positivity
  ring_nf
  simp only [abs_mul, abs_inv, abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)]
  have habs : |Real.sqrt (m ^ 2 + R ^ 2)| = Real.sqrt (m ^ 2 + R ^ 2) := abs_of_nonneg hs
  rw [habs]
  field_simp [show Real.sqrt (m ^ 2 + R ^ 2) ≠ 0 by positivity]

/-- A disk radius condition expressed directly in terms of the analytic tail. -/
theorem dirac_two_band_disk_tail_lt_of_radius
    (m R ε : ℝ) (hm : m ≠ 0) (hε : 0 < ε)
    (hR : |m| < 2 * ε * Real.sqrt (m ^ 2 + R ^ 2)) :
    |(∫ r in (0 : ℝ)..R, diracTwoBandRadialDensity m r) - m / (2 * |m|)| < ε := by
  rw [dirac_two_band_disk_tail_eq m R hm]
  have hs : 0 < Real.sqrt (m ^ 2 + R ^ 2) := by positivity
  have hden : 0 < 2 * Real.sqrt (m ^ 2 + R ^ 2) := by positivity
  apply (div_lt_iff₀ hden).2
  nlinarith

end Coelestis.CondensedMatter
