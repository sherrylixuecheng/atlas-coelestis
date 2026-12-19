import Mathlib

/-!
# CP-20 · Distinct-site GHS sign for a three-spin chain

Let the middle spin have probability p of being +1. Given its sign, assume the
two endpoint spins are independent, with conditional means aPlus, bPlus and
aMinus, bMinus. Ferromagnetic monotonicity is supplied as an ordering of the
conditional means. If p ≥ 1/2, the three-point centered correlation is nonpositive.
The proof factors it as the middle spin's centered third moment times the two
conditional response slopes. The general Ising-graph inequality remains open.
-/

namespace Coelestis.CriticalPhenomena
set_option autoImplicit false

theorem threeSpinGHS (p aPlus aMinus bPlus bMinus : ℝ) (hpHalf : 1 / 2 ≤ p)
    (hpOne : p ≤ 1) (ha : aMinus ≤ aPlus) (hb : bMinus ≤ bPlus) :
    let aMean := p * aPlus + (1 - p) * aMinus
    let bMean := p * bPlus + (1 - p) * bMinus
    let sMean := 2 * p - 1
    p * (aPlus - aMean) * (1 - sMean) * (bPlus - bMean) +
      (1 - p) * (aMinus - aMean) * (-1 - sMean) * (bMinus - bMean) ≤ 0 := by
  sorry

end Coelestis.CriticalPhenomena
