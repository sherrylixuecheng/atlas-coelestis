import CoelestisStatements.SoftMatter.OnsagerQuadrupoleSubspinodal

import Mathlib.Analysis.Real.Pi.Bounds

import Mathlib.Analysis.Complex.ExponentialBounds

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# PS-47 · The equal-energy trial on `[0, 1/2]` is a cutoff artefact

Theory: one-parameter quadrupolar family `1 + t P₂` with orientation entropy `S(t)` and
interaction gain `α t²`; the density is nonnegative for `-1 ≤ t ≤ 2`.

Result: if an amplitude `t ∈ (0, 1/2]` has the same free energy as the isotropic state at coupling
`α`, that is `S(t) = α t²`, then the admissible amplitude `1` has strictly negative free-energy
difference, `S(1) - α < 0`. So no ordered trial of amplitude at most `1/2` can be tied with the
isotropic state and be a minimizer over the admissible range.

Proof idea: `(1+s) log(1+s) ≥ s + s²/2 - s³/6 + s⁴/18` on `[-1/2, 1/2]` gives
`S(t)/t² ≥ 1/10 - t/105 + t²/210 ≥ 27/280`, while `S(1) = log 2 - 1 + 2√3 π/27 < 27/280`.
Catalogue id: PS-47. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

open MeasureTheory Set

/-- Quartic lower bound for the relative-entropy integrand on `[-1/2, 1/2]`. -/
theorem onsager_scalar_entropy_quartic_lower (s : ℝ) (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 18 ≤ (1 + s) * Real.log (1 + s) := by
  sorry

/-- Fourth isotropic moment of the quadrupole, `⟨P₂⁴⟩ = 3/35`. -/
theorem onsager_quadrupole_fourth_moment :
    (∫ x in (-1 : ℝ)..1, onsagerTrialQuadrupole x ^ 4 / 2) = 3 / 35 := by
  sorry

/-- Entropy lower bound with a positive quartic term. -/
theorem onsager_quadrupole_entropy_quartic_lower (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    t ^ 2 / 10 - t ^ 3 / 105 + t ^ 4 / 210 ≤ onsagerQuadrupoleEntropy t := by
  sorry

/-- Closed form at amplitude one: `S(1) = log 2 - 1 + 2√3 π/27`. -/
theorem onsager_quadrupole_entropy_one :
    onsagerQuadrupoleEntropy 1 = Real.log 2 - 1 + 2 * Real.sqrt 3 * Real.pi / 27 := by
  sorry

/-- Numerical upper bound `S(1) < 27/280`. -/
theorem onsager_quadrupole_entropy_one_lt : onsagerQuadrupoleEntropy 1 < 27 / 280 := by
  sorry

/-- **Cutoff artefact.** A tie with the isotropic state at an amplitude in `(0, 1/2]` implies that
amplitude `1` has strictly lower free energy than both. -/
theorem onsager_quadrupole_tie_not_minimal {α t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 2)
    (hTie : onsagerQuadrupoleEntropy t - α * t ^ 2 = 0) :
    onsagerQuadrupoleEntropy 1 - α * 1 ^ 2 < 0 := by
  sorry

end Coelestis.SoftMatter
