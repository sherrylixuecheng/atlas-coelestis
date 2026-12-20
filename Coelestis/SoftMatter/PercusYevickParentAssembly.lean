import Coelestis.SoftMatter.PercusYevickBaxterCore
import Coelestis.SoftMatter.PercusYevickCompressibility

/-!
# PS-21 · Parent-level Baxter and compressibility consequences

This module joins the two explicit finite hard-sphere routes already formalized:
the reduced Baxter equation fixes the core direct-correlation polynomial, while
the zero-wavevector compressibility route fixes the rational pressure derivative.
The Ornstein–Zernike reduction and the thermodynamic identification of the two
routes remain assumptions of the parent theory.
-/

set_option autoImplicit false
namespace Coelestis.SoftMatter

/-- The finite Baxter core and compressibility formulas hold together below close packing. -/
theorem percusYevick_parent_core_and_compressibility
    (η a b r c : ℝ) (hη : η < 1) (hr : 0 < r)
    (ha : a = 1 - 12 * η * (∫ x in (0 : ℝ)..1, percusYevickBaxterFactor a b x))
    (hb : b = 12 * η * (∫ x in (0 : ℝ)..1, x * percusYevickBaxterFactor a b x))
    (hDirect : r * c = -(a * r + b) +
      12 * η * (∫ x in r..1, (a * x + b) * percusYevickBaxterFactor a b (x - r))) :
    c = percusYevickCore η r ∧
      HasDerivAt (fun x : ℝ => x * (1 + x + x ^ 2) / (1 - x) ^ 3)
        ((1 + 2 * η) ^ 2 / (1 - η) ^ 4) η := by
  constructor
  · exact percusYevick_baxter_core η a b r c hη hr ha hb hDirect
  · exact percusYevick_reduced_pressure η hη

end Coelestis.SoftMatter
