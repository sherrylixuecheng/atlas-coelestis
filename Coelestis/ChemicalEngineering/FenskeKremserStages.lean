import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fenske and Kremser equations from ideal-stage balances (CE-03)

Two textbook stage-count formulas are derived here from the stage equations
themselves rather than taken as definitions.

**Fenske (total reflux).** A binary mixture with constant relative volatility
`α > 0` has the equilibrium vapour fraction `y = α x / (1 + (α - 1) x)` over a
liquid with light-component fraction `x`. Stages are numbered from the top:
`x 0` is the distillate composition (total condenser) and `x k`, `1 ≤ k ≤ N`,
is the liquid leaving equilibrium stage `k`, with `x N` the bottom product
(the reboiler counted as the last equilibrium stage). At total reflux the
operating line is the diagonal: the vapour rising from stage `k + 1` has the
composition of the liquid leaving stage `k`, so `x k = y (x (k + 1))`.
All fractions lie in `[0, 1)`. The odds `x / (1 - x)` then grow by exactly
`α` per stage, so the separation ratio between top and bottom equals `α ^ N`,
and for `α > 1` the stage count is `log(separation ratio) / log α`. This is the
value of `ChemPaperLib.ChemicalEngineering.Separations.fenskeNmin α (x N) (x 0)`
(FormalChem, CE-03.1), whose definition encodes the same quotient.

**Kremser (countercurrent absorber).** `N` equilibrium stages are numbered from
the liquid inlet. Constant liquid and gas flows `L` and `V > 0` (solute-free
basis, dilute), linear equilibrium `y j = m x j` with `m > 0` on every stage,
and solvent entering solute-free (`x 0 = 0`). The gas enters below stage `N`
with fraction `y (N + 1) ≠ 0` and leaves stage `1` with `y 1`. The solute
balance on stage `j + 1` reads `L x j + V y (j + 2) = L x (j + 1) + V y (j + 1)`.
With absorption factor `A = L / (m V) ≠ 1` the balances give the closed
profile `(A - 1) y (j + 1) = (A ^ (j + 1) - 1) y 1`, and the fraction absorbed
`(y (N + 1) - y 1) / y (N + 1)` equals `(A ^ (N + 1) - A) / (A ^ (N + 1) - 1)`,
the `A ≠ 1` branch of `ChemPaperLib.ChemicalEngineering.Separations.kremserRecovery`
(CE-03.3). Atlas entry CE-15 starts from the increment recurrence; here the
recurrence itself is derived from the balances and the equilibrium law.

Proof sketch: one-line algebra for the odds map, induction along the column for
Fenske; for Kremser, the balances give the increment relation, induction gives
the closed profile, and cross-multiplication gives the recovery.

Not covered: finite reflux, minimum reflux (Underwood), nonconstant relative
volatility, Murphree or other stage efficiencies, the `A = 1` limit, varying
flows, nonlinear equilibrium and heat effects.
Catalogue parent: CE-03. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ChemicalEngineering

/-- Equilibrium vapour fraction over liquid fraction `x` at constant relative
volatility `α`. -/
noncomputable def relVolEquilibrium (α x : ℝ) : ℝ :=
  α * x / (1 + (α - 1) * x)

/-- Odds `x / (1 - x)` of the light component. -/
noncomputable def moleFractionOdds (x : ℝ) : ℝ :=
  x / (1 - x)

/-- One equilibrium stage multiplies the odds by the relative volatility. -/
theorem moleFractionOdds_relVolEquilibrium {α x : ℝ} (hα : 0 < α) (hx0 : 0 ≤ x)
    (hx1 : x < 1) :
    moleFractionOdds (relVolEquilibrium α x) = α * moleFractionOdds x := by
  have hD : 0 < 1 + (α - 1) * x := by nlinarith [mul_nonneg hα.le hx0]
  have hOne : 1 - relVolEquilibrium α x = (1 - x) / (1 + (α - 1) * x) := by
    unfold relVolEquilibrium
    rw [eq_div_iff hD.ne', sub_mul, div_mul_cancel₀ _ hD.ne']
    ring
  unfold moleFractionOdds
  rw [hOne]
  unfold relVolEquilibrium
  rw [div_div_div_cancel_right₀ hD.ne']
  ring

/-- Total-reflux column: the distillate odds are `α ^ k` times the odds of the
liquid on stage `k`. -/
theorem fenske_odds_profile {α : ℝ} (hα : 0 < α) (N : ℕ) (x : ℕ → ℝ)
    (hRange : ∀ k ≤ N, 0 ≤ x k ∧ x k < 1)
    (hTotalReflux : ∀ k < N, x k = relVolEquilibrium α (x (k + 1))) :
    ∀ k ≤ N, moleFractionOdds (x 0) = α ^ k * moleFractionOdds (x k) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hPrev := ih (by omega)
    have hStep : moleFractionOdds (x k) = α * moleFractionOdds (x (k + 1)) := by
      rw [hTotalReflux k (by omega)]
      exact moleFractionOdds_relVolEquilibrium hα (hRange (k + 1) hk).1 (hRange (k + 1) hk).2
    rw [hPrev, hStep]
    ring

/-- Fenske separation ratio at total reflux: top-to-bottom odds ratio `α ^ N`. -/
theorem fenske_separation_ratio {α : ℝ} (hα : 0 < α) (N : ℕ) (x : ℕ → ℝ)
    (hRange : ∀ k ≤ N, 0 ≤ x k ∧ x k < 1) (hBottom : 0 < x N)
    (hTotalReflux : ∀ k < N, x k = relVolEquilibrium α (x (k + 1))) :
    moleFractionOdds (x 0) / moleFractionOdds (x N) = α ^ N := by
  have hProfile := fenske_odds_profile hα N x hRange hTotalReflux N le_rfl
  have hPos : 0 < moleFractionOdds (x N) := by
    unfold moleFractionOdds
    exact div_pos hBottom (sub_pos.mpr (hRange N le_rfl).2)
  rw [hProfile, mul_div_assoc, div_self hPos.ne', mul_one]

/-- Fenske minimum-stage equation: for `α > 1` the number of equilibrium stages
at total reflux is `log(separation ratio) / log α`. -/
theorem fenske_min_stages {α : ℝ} (hα : 1 < α) (N : ℕ) (x : ℕ → ℝ)
    (hRange : ∀ k ≤ N, 0 ≤ x k ∧ x k < 1) (hBottom : 0 < x N)
    (hTotalReflux : ∀ k < N, x k = relVolEquilibrium α (x (k + 1))) :
    (N : ℝ) = Real.log (moleFractionOdds (x 0) / moleFractionOdds (x N)) / Real.log α := by
  rw [fenske_separation_ratio (by linarith) N x hRange hBottom hTotalReflux, Real.log_pow,
    mul_div_cancel_right₀ _ (Real.log_pos hα).ne']

/-- Countercurrent absorber: the stage balances and linear equilibrium give the
closed gas-composition profile `(A - 1) y (j + 1) = (A ^ (j + 1) - 1) y 1`. -/
theorem kremser_closed_profile (N : ℕ) {L V m A : ℝ} (hV : 0 < V) (hm : 0 < m)
    (hFactor : A = L / (m * V)) (x y : ℕ → ℝ) (hFresh : x 0 = 0)
    (hEquil : ∀ j, 1 ≤ j → j ≤ N → y j = m * x j)
    (hBalance : ∀ j < N, L * x j + V * y (j + 2) = L * x (j + 1) + V * y (j + 1)) :
    ∀ j ≤ N, (A - 1) * y (j + 1) = (A ^ (j + 1) - 1) * y 1 := by
  have hL : L = A * (m * V) := by
    rw [hFactor, div_mul_cancel₀ L (mul_pos hm hV).ne']
  have hInc : ∀ j < N, y (j + 2) - y (j + 1) = A * (m * x (j + 1) - m * x j) := by
    intro j hj
    have hB := hBalance j hj
    rw [hL] at hB
    apply mul_left_cancel₀ hV.ne'
    linear_combination hB
  have hQ : ∀ j ≤ N, y (j + 1) - m * x j = A ^ j * y 1 := by
    intro j
    induction j with
    | zero => intro _; simp [hFresh]
    | succ j ih =>
      intro hj
      have hPrev := ih (by omega)
      have hE : y (j + 1) = m * x (j + 1) := hEquil (j + 1) (by omega) hj
      have hI : y (j + 1 + 1) - y (j + 1) = A * (m * x (j + 1) - m * x j) :=
        hInc j (by omega)
      linear_combination hI + (1 - A) * hE + A * hPrev
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hPrev := ih (by omega)
    have hE : y (j + 1) = m * x (j + 1) := hEquil (j + 1) (by omega) hj
    have hQ' : y (j + 1 + 1) - m * x (j + 1) = A ^ (j + 1) * y 1 := hQ (j + 1) hj
    linear_combination hPrev + (A - 1) * hQ' - (A - 1) * hE

/-- Kremser equation from the stage balances: with absorption factor
`A = L / (m V) ≠ 1` and solute-free entering solvent, the fraction of the entering
solute absorbed is `(A ^ (N + 1) - A) / (A ^ (N + 1) - 1)`. -/
theorem kremser_recovery_of_stage_balances (N : ℕ) {L V m A : ℝ} (hV : 0 < V) (hm : 0 < m)
    (hFactor : A = L / (m * V)) (hA : A ≠ 1) (x y : ℕ → ℝ) (hFresh : x 0 = 0)
    (hEquil : ∀ j, 1 ≤ j → j ≤ N → y j = m * x j)
    (hBalance : ∀ j < N, L * x j + V * y (j + 2) = L * x (j + 1) + V * y (j + 1))
    (hFeed : y (N + 1) ≠ 0) :
    (y (N + 1) - y 1) / y (N + 1) = (A ^ (N + 1) - A) / (A ^ (N + 1) - 1) := by
  have hClosed := kremser_closed_profile N hV hm hFactor x y hFresh hEquil hBalance N le_rfl
  have hA1 : A - 1 ≠ 0 := sub_ne_zero.mpr hA
  have hc : A ^ (N + 1) - 1 ≠ 0 := by
    intro h
    apply hFeed
    have h0 : (A - 1) * y (N + 1) = 0 := by rw [hClosed, h, zero_mul]
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd h1 hA1
    · exact h1
  rw [div_eq_div_iff hFeed hc]
  linear_combination hClosed

end Coelestis.ChemicalEngineering
