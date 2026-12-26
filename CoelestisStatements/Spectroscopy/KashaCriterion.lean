import Mathlib.Tactic
import CoelestisStatements.Spectroscopy.KashaEnergyGap

/-!
# SP-10 · The two-state Kasha criterion is sharp

**Theory.** In the two-state scheme of `KashaEnergyGap` the higher state emits with rate `kRad`
or converts with rate `kIC` to the lowest state, which emits with probability `yieldLow`.

**Results.** The bound `ε/(1+ε)` on the higher-state photon fraction is equivalent to
`kRad ≤ ε yieldLow kIC`. Fast internal conversion alone, `kRad ≤ ε kIC`, does not suffice: with
`kRad = 1`, `kIC = 100`, `yieldLow = 1/1000` ten photons in eleven come from the higher state.
This is the pattern of azulene, whose lowest excited singlet hardly emits.

**Proof sketch.** Clear positive denominators.

**Not covered.** The experimental values and the mechanism of the fast decay of the lowest state.
Catalogue id: SP-10 (counterexample). Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Spectroscopy

/-- The photon-fraction bound holds exactly under the yield-weighted rate condition. -/
theorem higherStatePhotonFraction_le_iff {kRad kIC yieldLow ε : ℝ} (hRad : 0 ≤ kRad)
    (hIC : 0 < kIC) (hYield : 0 < yieldLow) (hε : 0 ≤ ε) :
    higherStatePhotonFraction kRad kIC yieldLow ≤ ε / (1 + ε) ↔
      kRad ≤ ε * (yieldLow * kIC) := by
  sorry

/-- Dropping the yield of the lowest state from the criterion makes it false. -/
theorem kasha_fails_without_yield :
    ¬ ∀ kRad kIC yieldLow ε : ℝ, 0 ≤ kRad → 0 < kIC → 0 < yieldLow → yieldLow ≤ 1 → 0 ≤ ε →
      kRad ≤ ε * kIC → higherStatePhotonFraction kRad kIC yieldLow ≤ ε / (1 + ε) := by
  sorry

end Coelestis.Spectroscopy
