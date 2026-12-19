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
  dsimp
  have hfactor :
      p * (aPlus - (p * aPlus + (1 - p) * aMinus)) * (1 - (2 * p - 1)) *
          (bPlus - (p * bPlus + (1 - p) * bMinus)) +
        (1 - p) * (aMinus - (p * aPlus + (1 - p) * aMinus)) * (-1 - (2 * p - 1)) *
          (bMinus - (p * bPlus + (1 - p) * bMinus)) =
        (2 * p * (1 - p) * (aPlus - aMinus) * (bPlus - bMinus)) * (1 - 2 * p) := by ring
  rw [hfactor]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

end Coelestis.CriticalPhenomena
