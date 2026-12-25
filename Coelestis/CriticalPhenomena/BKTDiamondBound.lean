import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Conditional diamond-boundary step of the planar XY proof (supporting module, used by CP-101)

Van Engelenburg and Lis (2023), proof of Theorem 1, use the sum of the correlations
on the radius-`2n` diamond, which has `8n` vertices. The correlation at the
common corner bounds the diamond correlations from above and the radius-`n`
square correlations from below. Here the boundary size, sum estimate and
comparison inequalities are hypotheses. Their derivation for the XY Gibbs model
and the existence of the transition are outside this statement.
-/

open scoped BigOperators

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

/-- A unit lower bound on the diamond sum yields the inverse-radius lower bound
on the square boundary using a common comparison value. -/
theorem bkt_square_lower_of_diamond_sum {ι : Type*} (diamond square : Finset ι)
    (n : ℕ) (correlation : ι → ℝ) (corner : ℝ) (hn : 0 < n)
    (hcard : diamond.card = 8 * n)
    (hsum : 1 ≤ ∑ w ∈ diamond, correlation w)
    (hdiamond : ∀ w ∈ diamond, correlation w ≤ corner)
    (hsquare : ∀ v ∈ square, corner ≤ correlation v) :
    ∀ v ∈ square, 1 / (8 * (n : ℝ)) ≤ correlation v := by
  have hpositive : (0 : ℝ) < 8 * (n : ℝ) := by positivity
  have hcorner : 1 ≤ (8 * (n : ℝ)) * corner := calc
    1 ≤ ∑ w ∈ diamond, correlation w := hsum
    _ ≤ ∑ _w ∈ diamond, corner := Finset.sum_le_sum hdiamond
    _ = (8 * (n : ℝ)) * corner := by simp [hcard]
  have hlower : 1 / (8 * (n : ℝ)) ≤ corner :=
    (div_le_iff₀ hpositive).2 (by simpa [mul_comm] using hcorner)
  exact fun v hv => hlower.trans (hsquare v hv)

end Coelestis.CriticalPhenomena
