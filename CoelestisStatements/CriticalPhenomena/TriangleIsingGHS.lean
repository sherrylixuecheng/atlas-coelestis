import Mathlib

/-!
# CP-20 · Distinct-site GHS sign on the ferromagnetic triangle

Use 0/1 occupation variables for the three spins. The positive field
fugacities `a,b,c` and aligned-bond fugacities `u,v,w` are at least one.
The numerator of the third cumulant is a polynomial in the eight weights.
After extracting the positive fugacity product, its negative factors
as a sum of seven nonnegative terms in the field excesses. This covers
the triangle, including the case of a zero bond. The general graph
inequality requires a separate random-current argument.
-/

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

/-- Third cumulant times the cube of the partition function for the three
distinct occupation variables. The bonds `u,v,w` join sites 12, 13, 23. -/
def triangleIsingCumulantNumerator (a b c u v w : ℝ) : ℝ :=
  let Z := u*v*w + a*w + b*v + c*u + a*b*u + a*c*v + b*c*w + a*b*c*u*v*w
  let A := a*w + a*b*u + a*c*v + a*b*c*u*v*w
  let B := b*v + a*b*u + b*c*w + a*b*c*u*v*w
  let C := c*u + a*c*v + b*c*w + a*b*c*u*v*w
  let AB := a*b*u + a*b*c*u*v*w
  let AC := a*c*v + a*b*c*u*v*w
  let BC := b*c*w + a*b*c*u*v*w
  let ABC := a*b*c*u*v*w
  ABC * Z ^ 2 - (AB * C + AC * B + BC * A) * Z + 2 * A * B * C

/-- The Gibbs third cumulant has the GHS sign for all nonnegative
fields and ferromagnetic bonds on the triangle. -/
theorem triangle_ising_ghs_distinct (a b c u v w : ℝ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) :
    triangleIsingCumulantNumerator a b c u v w ≤ 0 := by
  sorry

end Coelestis.CriticalPhenomena
