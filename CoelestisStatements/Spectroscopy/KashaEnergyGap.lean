import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Kasha's rule and the weak-coupling energy-gap law (SP-10)

Fix one spin multiplicity and two electronically excited states. From the higher state,
constant competing rates `kRad` and `kIC` lead to emission or irreversible internal
conversion to the lowest state. The latter emits with probability `yieldLow`. Conditional on
an emitted photon, the common total-rate denominator cancels from both first-event weights.
The higher-state photon fraction is then at most `ε / (1 + ε)` when `kRad ≤ ε * (yieldLow * kIC)`.
This model excludes repopulation and intersystem crossing pathways that feed either state.

The second model assumes the low-temperature, weak-displacement, large-gap saddle-point
approximation of Englman–Jortner (1970), Eq. (5.7). In units `x = ΔE / (ℏ ωM)`, let
`S = d εM / (ℏ ωM)` be the total Huang–Rhys factor of the accepting modes of maximum
frequency. The gap-independent constant `A` absorbs the electronic coupling and fixed
frequency factors. The model rate is `A exp(-x (log (x/S) - 1)) / √x`. The logarithm grows
strictly with the gap, giving strict decrease on `exp(1) * S ≤ x` at fixed `A` and `S`.
This proves a property of the saddle-point expression. Its derivation, approximation error,
strong-displacement regime, and conical intersections are outside this model.
-/

namespace Coelestis.Spectroscopy

/-- The conditional higher-state photon fraction in the irreversible two-state scheme. -/
noncomputable def higherStatePhotonFraction (kRad kIC yieldLow : ℝ) : ℝ :=
  kRad / (kRad + yieldLow * kIC)

/-- The lowest state's fluorescence yield enters the Kasha rate-competition criterion. -/
theorem kasha_higherStatePhotonFraction_le {kRad kIC yieldLow ε : ℝ}
    (hRad : 0 ≤ kRad) (hIC : 0 < kIC) (hYield : 0 < yieldLow) (_hYieldLe : yieldLow ≤ 1)
    (hε : 0 ≤ ε) (hFast : kRad ≤ ε * (yieldLow * kIC)) :
    higherStatePhotonFraction kRad kIC yieldLow ≤ ε / (1 + ε) := by
  sorry

/-- Englman–Jortner Eq. (5.7) in gap units of the highest accepting vibrational quantum. -/
noncomputable def weakCouplingGapRate (A S x : ℝ) : ℝ :=
  A * Real.exp (-(x * (Real.log (x / S) - 1))) / Real.sqrt x

/-- At fixed accepting-mode displacement and prefactor, the model rate strictly decreases
with the gap in the region where the logarithmic suppression coefficient is nonnegative. -/
theorem weakCouplingGapRate_lt {A S x y : ℝ} (hA : 0 < A) (hS : 0 < S)
    (hLarge : Real.exp 1 * S ≤ x) (hGap : x < y) :
    weakCouplingGapRate A S y < weakCouplingGapRate A S x := by
  sorry

end Coelestis.Spectroscopy
