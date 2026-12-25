import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import CoelestisStatements.VibrationRotation.FranckCondon
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling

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

/-!
## SP-10 · Energy-gap law from Poisson Franck–Condon factors (single accepting mode, `T = 0`)

**Theory.** The energy-gap law for nonradiative decay (Englman and Jortner, 1970): in the weak
coupling limit the rate falls off roughly like `exp(−N (log(N/S) − 1))` with the gap `N`
measured in accepting-mode quanta and Huang–Rhys factor `S`.

**What changes against SP-10.2.** There the saddle-point rate expression
`weakCouplingGapRate` is a definition, and only its monotonicity is proved. Here the rate is
built from the vibronic overlaps instead. Model: one accepting harmonic mode of equal frequency
in both electronic states, displaced by `d` (VR-08), zero temperature, the Condon approximation,
and the golden rule with energy conservation, so the rate for a gap of `N` quanta is
`C · |⟨N|0⟩|²` (`franckCondonGapRate`), where the prefactor `C ≥ 0` collects the electronic
coupling and density factors. The overlaps are the Poisson factors `e^{−S} Sᴺ/N!` with
`S = d²/2`, *derived* in VR-08 (`fcFactor_eq_poisson`).

Derived here:
* the rate strictly decreases with each extra quantum of gap once `N + 1 > S`;
* `|⟨N|0⟩|² ≤ e^{−S} (e S / N)ᴺ` from `N! ≥ (N/e)ᴺ`;
* hence the rate is at most `C e^{−S} exp(−N (log(N/S) − 1))`, the Englman–Jortner exponent.

Not covered: several accepting modes, frequency changes, finite temperature, the `1/√N`
prefactor of the saddle-point formula (here only an upper bound), and non-integer gaps.

Catalogue id: SP-10 (uses VR-08). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Spectroscopy

open Coelestis.VibrationRotation

/-- Zero-temperature golden-rule rate for a gap of `N` quanta of a single displaced accepting
mode: prefactor `C` times the Franck–Condon factor `|⟨N|0⟩|²`. -/
noncomputable def franckCondonGapRate (C d : ℝ) (N : ℕ) : ℝ := C * fcFactor d N

/-- **Energy-gap law, monotone form.** Past the Poisson maximum (`S < N + 1`) one more quantum
of gap strictly lowers the rate. -/
theorem franckCondonGapRate_succ_lt {C d : ℝ} {N : ℕ} (hC : 0 < C) (hd : d ≠ 0)
    (hGap : huangRhys d < (N : ℝ) + 1) :
    franckCondonGapRate C d (N + 1) < franckCondonGapRate C d N := by
  sorry


/-- **Large-gap bound on the Franck–Condon factor.** `|⟨N|0⟩|² ≤ e^{−S} (e S / N)ᴺ`. -/
theorem fcFactor_le_gapBound (d : ℝ) {N : ℕ} (hN : 0 < N) :
    fcFactor d N ≤ Real.exp (-huangRhys d) * (Real.exp 1 * huangRhys d / N) ^ N := by
  sorry


/-- **Energy-gap law, exponential form.** The golden-rule rate is bounded by the
Englman–Jortner exponent: `k_N ≤ C e^{−S} exp(−N (log(N/S) − 1))`. -/
theorem franckCondonGapRate_le_englmanJortner {C d : ℝ} {N : ℕ} (hC : 0 ≤ C) (hd : d ≠ 0)
    (hN : 0 < N) :
    franckCondonGapRate C d N ≤
      C * Real.exp (-huangRhys d) *
        Real.exp (-((N : ℝ) * (Real.log ((N : ℝ) / huangRhys d) - 1))) := by
  sorry


end Coelestis.Spectroscopy

/-!
## SP-10 · The `1/√N` prefactor: Englman–Jortner asymptotics from Stirling's formula

In the same single-mode model, the golden-rule rate `C e^{−S} Sᴺ/N!` divided by the
Englman–Jortner Eq. (5.7) expression `weakCouplingGapRate A S N` with `A = C e^{−S}/√(2π)` is
exactly `√(2π N) (N/e)ᴺ / N!` (`franckCondonGapRate_div_weakCouplingGapRate`), which tends to `1`
by Stirling's formula (`franckCondonGapRate_tendsto_weakCouplingGapRate`). So the assumed
saddle-point rate of SP-10.2, prefactor included, is the large-gap asymptotic form of the derived
Franck–Condon rate. Not covered: several accepting modes and finite temperature. Added by Claude
Opus 5.5 medium (SP-10.5, SP-10.6).
-/

namespace Coelestis.Spectroscopy

open Coelestis.VibrationRotation Filter Topology

/-- **Exact ratio to the Englman–Jortner expression.** For `N ≥ 1`, the Franck–Condon rate
divided by `weakCouplingGapRate (C e^{−S}/√(2π)) S N` is `√(2π N) (N/e)ᴺ / N!`. -/
theorem franckCondonGapRate_div_weakCouplingGapRate {C d : ℝ} {N : ℕ} (hC : C ≠ 0)
    (hd : d ≠ 0) (hN : 0 < N) :
    franckCondonGapRate C d N /
        weakCouplingGapRate (C * Real.exp (-huangRhys d) / Real.sqrt (2 * Real.pi))
          (huangRhys d) N =
      Real.sqrt (2 * Real.pi * N) * ((N : ℝ) / Real.exp 1) ^ N / N.factorial := by
  sorry

/-- **Englman–Jortner asymptotics.** As the gap `N → ∞`, the Franck–Condon rate is asymptotic
to the Englman–Jortner expression `weakCouplingGapRate (C e^{−S}/√(2π)) S N`, `1/√N`
prefactor included: their ratio tends to `1`. -/
theorem franckCondonGapRate_tendsto_weakCouplingGapRate {C d : ℝ} (hC : C ≠ 0) (hd : d ≠ 0) :
    Tendsto (fun N : ℕ => franckCondonGapRate C d N /
        weakCouplingGapRate (C * Real.exp (-huangRhys d) / Real.sqrt (2 * Real.pi))
          (huangRhys d) N) atTop (𝓝 1) := by
  sorry

end Coelestis.Spectroscopy
