import CoelestisStatements.SoftMatter.TubeCoinPathExit
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# First exit on a fixed tube with independent random holding times (PS-11)

The absorbing fair-coin walk is the one in PS-81. An independent infinite
product supplies nonnegative holding times with a common probability law.
The nth holding time is spent before the nth toss, counting from zero. The
physical clock is the supremum of the durations accumulated along the
capped paths, so it includes the wait for the absorbing step. Independent
product marginals give the mean accumulated duration at a fixed coin
path and horizon. Tonelli and monotone convergence remove the cap.
A finite holding mean yields an integrable real exit clock. The holding
law is prescribed, without a microscopic derivation or a renewal model.

Catalogue parent: PS-11. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory
open scoped BigOperators ENNReal

namespace Coelestis.SoftMatter

/-- The joint law of fair tosses and independent identically distributed holds. -/
noncomputable def tubeCoinClockMeasure (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν] :
    Measure ((ℕ → Bool) × (ℕ → ℝ≥0∞)) :=
  tubeCoinPathMeasure.prod (Measure.infinitePi (fun _ : ℕ ↦ ν))

/-- Accumulated holding time through absorption, with the supremum of capped
durations used on paths that exhaust every horizon. -/
noncomputable def tubeCoinPhysicalExit (m i : ℕ) (state : (ℕ → Bool) × (ℕ → ℝ≥0∞)) :
    ℝ≥0∞ :=
  ⨆ n : ℕ, ∑ k ∈ Finset.range (tubeCoinCappedExit m i (fun j : Fin n ↦ state.1 j.val)),
    state.2 k

/-- The extended mean physical duration is the mean step count times the
mean of one holding time. -/
theorem tube_coin_physical_exit_lintegral (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν]
    (m i : ℕ) (hm : 0 < m) (hi : i ≤ m) :
    (∫⁻ state, tubeCoinPhysicalExit m i state ∂tubeCoinClockMeasure ν) =
      ENNReal.ofReal ((i : ℝ) * ((m : ℝ) - i)) * ∫⁻ t, t ∂ν := by
  sorry

/-- Finite mean holds give an almost surely finite, integrable exit clock
whose real mean is the one-hold mean times i(m−i). -/
theorem tube_coin_physical_exit_integral (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν]
    (hν : (∫⁻ t, t ∂ν) ≠ ∞) (m i : ℕ) (hm : 0 < m) (hi : i ≤ m) :
    (∀ᵐ state ∂tubeCoinClockMeasure ν, tubeCoinPhysicalExit m i state < ∞) ∧
    Integrable (fun state ↦ (tubeCoinPhysicalExit m i state).toReal) (tubeCoinClockMeasure ν) ∧
    (∫ state, (tubeCoinPhysicalExit m i state).toReal ∂tubeCoinClockMeasure ν) =
      ((i : ℝ) * ((m : ℝ) - i)) * (∫⁻ t, t ∂ν).toReal := by
  sorry

end Coelestis.SoftMatter
