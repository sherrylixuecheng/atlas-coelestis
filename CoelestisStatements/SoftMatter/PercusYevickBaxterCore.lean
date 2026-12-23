import CoelestisStatements.SoftMatter.PercusYevickCoreMoment
import Mathlib

/-!
# PS-72 (scoped child of PS-21) · Hard-sphere core polynomial from the Baxter factor equations

Use diameter one and write the compact Baxter factor as
q(r)=a(r²−1)/2+b(r−1), its form on the unit core 0 < r ≤ 1. The theorems
assume only r > 0 and impose no cut-off r ≤ 1: for r > 1 they state the
algebraic (polynomial) continuation of the core identity, not the physical
Baxter factor or direct correlation, which vanish outside the core. The first and second
moment consistency equations fix a and b uniquely at packing
fraction below one. Substitution into the direct-correlation
Baxter formula yields the Wertheim–Thiele core coefficients.
The reduction of the convolution Ornstein–Zernike equation to these
Baxter factor equations is an explicit remaining step.
-/

set_option autoImplicit false
namespace Coelestis.SoftMatter

open MeasureTheory

/-- Quadratic Baxter factor on the hard-sphere core. -/
noncomputable def percusYevickBaxterFactor (a b r : ℝ) : ℝ :=
  a * (r ^ 2 - 1) / 2 + b * (r - 1)

/-- The two Baxter moment equations determine the factor coefficients. -/
theorem percusYevick_baxter_coefficients (η a b : ℝ) (hη : η < 1)
    (ha : a = 1 - 12 * η * (∫ r in (0 : ℝ)..1, percusYevickBaxterFactor a b r))
    (hb : b = 12 * η * (∫ r in (0 : ℝ)..1, r * percusYevickBaxterFactor a b r)) :
    a = (1 + 2 * η) / (1 - η) ^ 2 ∧ b = -(3 * η) / (2 * (1 - η) ^ 2) := by
  sorry

/-- The Baxter direct-correlation equation determines the core polynomial. -/
theorem percusYevick_baxter_core (η a b r c : ℝ) (hη : η < 1) (hr : 0 < r)
    (ha : a = 1 - 12 * η * (∫ x in (0 : ℝ)..1, percusYevickBaxterFactor a b x))
    (hb : b = 12 * η * (∫ x in (0 : ℝ)..1, x * percusYevickBaxterFactor a b x))
    (hDirect : r * c = -(a * r + b) +
      12 * η * (∫ x in r..1, (a * x + b) * percusYevickBaxterFactor a b (x - r))) :
    c = percusYevickCore η r := by
  sorry

end Coelestis.SoftMatter
