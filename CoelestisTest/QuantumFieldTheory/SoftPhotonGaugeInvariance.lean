import Coelestis.QuantumFieldTheory.SoftPhotonGaugeInvariance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the gauge invariance of the soft-photon factor

Fixture: an electron scattered by an external field, incoming `p₀ = (1, 0, 0, 0)` (`η₀ = −1`)
and outgoing `p₁ = (2, 0, 0, 1)` (`η₁ = +1`), both of charge `e = −1`; the soft photon has
`k = (1, 0, 0, 1)`, so `p₀·k = 1` and `p₁·k = 1`. Charge is conserved, `Σ η e = 0`.
A single charged line (`η = e = 1`) violates charge conservation and shifts by `c`.
-/

namespace Coelestis.QuantumFieldTheory.Test

open Coelestis.QuantumFieldTheory

private def pIn : Fin 4 → ℝ := ![1, 0, 0, 0]
private def pOut : Fin 4 → ℝ := ![2, 0, 0, 1]
private def kSoft : Fin 4 → ℝ := ![1, 0, 0, 1]

/-- Known answer: `p₀·k = 1` and `p₁·k = 1`; the null photon has `k·k = 0`. -/
example : minkowskiDot pIn kSoft = 1 ∧ minkowskiDot pOut kSoft = 1 ∧
    minkowskiDot kSoft kSoft = 0 := by
  norm_num [minkowskiDot, pIn, pOut, kSoft]

private lemma eikonal_ok : ∀ i, minkowskiDot (![pIn, pOut] i) kSoft ≠ 0 := by
  intro i; fin_cases i <;> norm_num [minkowskiDot, pIn, pOut, kSoft]

/-- Non-vacuity: the hypotheses hold and charge is conserved, so the soft factor is gauge
invariant. -/
example : ∀ (ε : Fin 4 → ℝ) (c : ℝ),
    softPhotonFactor ![-1, 1] ![-1, -1] ![pIn, pOut] (ε + c • kSoft) kSoft
      = softPhotonFactor ![-1, 1] ![-1, -1] ![pIn, pOut] ε kSoft :=
  (softPhotonFactor_gauge_invariant_iff _ _ _ _ eikonal_ok).mpr (by simp [Fin.sum_univ_two])

/-- Known answer: a single outgoing unit charge gives `S(ε + c k) − S(ε) = c`. -/
example (ε : Fin 4 → ℝ) (c : ℝ) :
    softPhotonFactor ![1] ![1] ![pOut] (ε + c • kSoft) kSoft
      = softPhotonFactor ![1] ![1] ![pOut] ε kSoft + c := by
  have h := softPhotonFactor_gauge_shift ![(1 : ℝ)] ![1] ![pOut] ε kSoft c
    (by intro i; fin_cases i; norm_num [minkowskiDot, pOut, kSoft])
  simpa [Fin.sum_univ_one] using h

end Coelestis.QuantumFieldTheory.Test
