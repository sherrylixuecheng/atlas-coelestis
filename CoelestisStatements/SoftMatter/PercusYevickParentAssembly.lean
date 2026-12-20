import CoelestisStatements.SoftMatter.PercusYevickBaxterCore
import CoelestisStatements.SoftMatter.PercusYevickCompressibility
import Mathlib
set_option autoImplicit false
namespace Coelestis.SoftMatter
open MeasureTheory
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
