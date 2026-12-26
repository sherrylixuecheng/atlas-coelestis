import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Adiabatic action of a slowly driven oscillator without an action-angle chart (CM-23)

Theory. Adiabatic invariance of `J = H/ω` for `q' = p`, `p' = -ω(t)² q`.

Assumptions. `ω > 0` differentiable, `g = ω'/(2 ω²)` differentiable with derivative `g'`; bounds
`|g| ≤ b ≤ 1/2` and `|g'| ≤ c` for `t ≥ 0`. For `ω(t) = Ω(ε t)` one has `b = O(ε)`, `c = O(ε²)`.

Main results.
* `corrected_action_hasDerivAt`: `(J + g q p)' = g' q p` exactly.
* `slow_oscillator_action_drift`: for `0 ≤ τ`,
  `|J(τ) - J(0)| ≤ (b (1 + 3 E) + 3 c τ E) J(0)` with `E = exp (2 c τ)`. No confinement of the
  trajectory and no smallness of the amplitude is assumed. With `τ = T/ε` this is `O(ε)`.
* `zero_frequency_drift`: for the perturbed action-angle flow of `CM-23` with frequency
  identically zero the drift at time `T/ε` equals `T`, so no bound `C ε` holds. The nonvanishing
  frequency in `adiabatic_action_drift_of_perturbation` cannot be dropped.

Proof sketch. Direct differentiation; `|q p| ≤ J`; Gronwall for `J + g q p`; mean value bound.

Not covered: general one-degree-of-freedom systems (Liouville-Arnold chart), all-order
invariants, turning points of `ω`.

Catalogue id: CM-23. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Set

/-- Oscillator action `H/ω` at state `(q, p)` and frequency `w`. -/
noncomputable def oscillatorAction (w q p : ℝ) : ℝ :=
  (p ^ 2 / w + w * q ^ 2) / 2

/-- The action dominates the correction term. -/
theorem abs_mul_le_oscillatorAction {w : ℝ} (hw : 0 < w) (q p : ℝ) :
    |q * p| ≤ oscillatorAction w q p := by
  sorry

/-- **Exact corrected action.** -/
theorem corrected_action_hasDerivAt (ω ω' g g' q p : ℝ → ℝ) (t : ℝ) (hω0 : ω t ≠ 0)
    (hω : HasDerivAt ω (ω' t) t) (hg : HasDerivAt g (g' t) t)
    (hgForm : g t = ω' t / (2 * ω t ^ 2))
    (hq : HasDerivAt q (p t) t) (hp : HasDerivAt p (-(ω t ^ 2 * q t)) t) :
    HasDerivAt (fun s => oscillatorAction (ω s) (q s) (p s) + g s * (q s * p s))
      (g' t * (q t * p t)) t := by
  sorry

/-- **Drift bound without a chart or a confinement hypothesis.** -/
theorem slow_oscillator_action_drift (ω ω' g g' q p : ℝ → ℝ) {b c τ : ℝ}
    (hωPos : ∀ t, 0 < ω t) (hω : ∀ t, HasDerivAt ω (ω' t) t)
    (hg : ∀ t, HasDerivAt g (g' t) t) (hgForm : ∀ t, g t = ω' t / (2 * ω t ^ 2))
    (hq : ∀ t, HasDerivAt q (p t) t) (hp : ∀ t, HasDerivAt p (-(ω t ^ 2 * q t)) t)
    (hb : ∀ t, 0 ≤ t → |g t| ≤ b) (hbHalf : b ≤ 1 / 2)
    (hc : ∀ t, 0 ≤ t → |g' t| ≤ c) (hτ : 0 ≤ τ) :
    |oscillatorAction (ω τ) (q τ) (p τ) - oscillatorAction (ω 0) (q 0) (p 0)| ≤
      (b * (1 + 3 * Real.exp (2 * c * τ)) + 3 * c * τ * Real.exp (2 * c * τ)) *
        oscillatorAction (ω 0) (q 0) (p 0) := by
  sorry

/-- **Counterexample at zero frequency.** For the angle-dependent perturbation `K = cos θ` with
unperturbed frequency identically zero, `I' = ε sin θ`, `θ' = 0`, `s' = ε`. For every constant `C`
and horizon `T > 0` there are `ε ∈ (0, 1]` and a trajectory whose action drift at time `T/ε`
exceeds `C ε`. -/
theorem zero_frequency_drift (C T : ℝ) (hT : 0 < T) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ z : ℝ → ℝ × ℝ × ℝ,
      (∀ t, HasDerivAt z (ε * Real.sin (z t).2.1, 0 + ε * 0, ε) t) ∧
        C * ε < |(z (T / ε)).1 - (z 0).1| := by
  sorry

end Coelestis.ClassicalMechanics
