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
  let U := u*v*w + u - v - w
  let V := u*v*w - u + v - w
  let W := u*v*w - u - v + w
  let P := u*v*w + u + v + w
  let Q := u^2*v^2*w^2 - u^2 - v^2 - w^2 + 2
  have ha' := sub_nonneg.mpr ha
  have hb' := sub_nonneg.mpr hb
  have hc' := sub_nonneg.mpr hc
  have hu' := sub_nonneg.mpr hu
  have hv' := sub_nonneg.mpr hv
  have hw' := sub_nonneg.mpr hw
  have hau : 0 ≤ a := zero_le_one.trans ha
  have hbu : 0 ≤ b := zero_le_one.trans hb
  have hcu : 0 ≤ c := zero_le_one.trans hc
  have huu : 0 ≤ u := zero_le_one.trans hu
  have hvv : 0 ≤ v := zero_le_one.trans hv
  have hww : 0 ≤ w := zero_le_one.trans hw
  have hU : 0 ≤ U := by
    dsimp [U]
    nlinarith [mul_nonneg hu' (show 0 ≤ v*w + 1 by positivity), mul_nonneg hv' hw']
  have hV : 0 ≤ V := by
    dsimp [V]
    nlinarith [mul_nonneg hv' (show 0 ≤ u*w + 1 by positivity), mul_nonneg hu' hw']
  have hW : 0 ≤ W := by
    dsimp [W]
    nlinarith [mul_nonneg hw' (show 0 ≤ u*v + 1 by positivity), mul_nonneg hu' hv']
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hwv : 0 ≤ v*w - 1 := by nlinarith [mul_nonneg hv' hw']
  have hwu : 0 ≤ u*w - 1 := by nlinarith [mul_nonneg hu' hw']
  have hvu : 0 ≤ u*v - 1 := by nlinarith [mul_nonneg hu' hv']
  have hu2 : 0 ≤ u^2 - 1 := by nlinarith [mul_nonneg hu' (show 0 ≤ u + 1 by positivity)]
  have hv2 : 0 ≤ v^2 - 1 := by nlinarith [mul_nonneg hv' (show 0 ≤ v + 1 by positivity)]
  have hw2 : 0 ≤ w^2 - 1 := by nlinarith [mul_nonneg hw' (show 0 ≤ w + 1 by positivity)]
  have hQ : 0 ≤ Q := by
    have htwo : 0 ≤ v^2*w^2 - 1 := by nlinarith [mul_nonneg hv2 hw2]
    dsimp [Q]
    nlinarith [mul_nonneg hu2 htwo, mul_nonneg hv2 hw2]
  have he :
      -triangleIsingCumulantNumerator a b c u v w =
        a*b*c * ((a-1)*(b-1)*(c-1)*u*v*w*Q +
          (a-1)*(b-1)*u*(v*w-1)*U*P +
          (a-1)*(c-1)*v*(u*w-1)*V*P +
          (b-1)*(c-1)*w*(u*v-1)*W*P +
          (a-1)*V*U*P + (b-1)*W*U*P + (c-1)*W*V*P) := by
    dsimp [triangleIsingCumulantNumerator, U, V, W, P, Q]
    ring
  apply neg_nonneg.mp
  rw [he]
  positivity

end Coelestis.CriticalPhenomena
