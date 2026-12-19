import Coelestis.DFT.CoulombLensIntegral

/-! # At center separation two the radial coefficient is π/2. -/
namespace CoelestisTest.DFT

open Coelestis.DFT Real Set MeasureTheory

example : (∫ r : ℝ in Ioi (2 / 2), (π / 12) * (4 * r + 2) * (2 * r - 2) ^ 2 / r ^ 5) = π / 2 :=
  coulomb_lens_radial_integral (by norm_num)

end CoelestisTest.DFT
