import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# DF-32 · Radial Coulomb kernel from the equal-ball lens formula

The volume of the overlap of equal balls of radius r at separation d
is modeled by π(4r+d)(2r−d)²/12 when r≥d/2. Integrating this supplied
lens-volume formula against r⁻⁵ gives π/d. This is the radial
coefficient in the Coulomb ball-overlap representation; the
geometric derivation of the lens formula and the occupation integral
are separate steps.
-/
namespace Coelestis.DFT

open Real Set MeasureTheory

/-- The coefficient of the Coulomb kernel in the radial lens integral. -/
theorem coulomb_lens_radial_integral {d : ℝ} (hd : 0 < d) :
    (∫ r : ℝ in Ioi (d / 2), (π / 12) * (4 * r + d) * (2 * r - d) ^ 2 / r ^ 5)
      = π / d := by
  sorry

end Coelestis.DFT
