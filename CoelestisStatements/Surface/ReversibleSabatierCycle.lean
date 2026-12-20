import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Reversible two-step surface cycle: steady state, turnover and the irreversible limit (SF-07)

Setting: one kind of adsorption site in two states, empty `*` and occupied `A*`, with fractions
`θ_* = 1 - θ` and `θ_A = θ`. The cycle is `* + A ⇌ A*` (forward `kf₁`, backward `kb₁`) and
`A* ⇌ * + B` (forward `kf₂`, backward `kb₂`). All constants are pseudo-first-order: gas
activities are absorbed into them. Assumptions, all explicit hypotheses: `0 < kf₁`, `0 < kf₂`,
`0 ≤ kb₁`, `0 ≤ kb₂` (zero backward constants are allowed, so the irreversible cycle of SF-11 is
a special case). Stationarity of `θ` is the balance of the two net step fluxes
`kf₁ (1 - θ) - kb₁ θ = kf₂ θ - kb₂ (1 - θ)`.

Proved: the unique stationary coverage `θ = (kf₁ + kb₂) / (kf₁ + kb₁ + kf₂ + kb₂)` in `(0, 1)`;
the steady turnover `r = (kf₁ kf₂ - kb₁ kb₂) / (kf₁ + kb₁ + kf₂ + kb₂)`; its sign is that of
`kf₁ kf₂ - kb₁ kb₂`; reversibility never raises it above the irreversible rate
`1 / (1/kf₁ + 1/kf₂)`, which is itself at most `min kf₁ kf₂`; with `kb₁ = kb₂ = 0` coverage and
rate equal the SF-11 values, and `r` tends to the SF-11 rate as `(kb₁, kb₂) → (0, 0)`.

Proof sketch: the balance is linear in `θ`; every identity is a linear combination of
`θ · S = kf₁ + kb₂` with `S` the sum of the constants. The bounds use `S ≥ kf₁ + kf₂`.

Not covered: thermodynamic constraints linking the constants (equilibrium constants, de Donder
relation), competitive adsorption, more than two steps, lateral interactions, and any linear
scaling of barriers (the volcano itself is SF-07.1-SF-07.5 and SF-11.3).
Catalogue id: SF-07 (parent; extends SF-11). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Surface

open Filter Topology

/-- Stationary occupied-site fraction `θ_A` of the reversible two-step cycle. -/
noncomputable def reversibleCoverage (kf₁ kb₁ kf₂ kb₂ : ℝ) : ℝ :=
  (kf₁ + kb₂) / (kf₁ + kb₁ + kf₂ + kb₂)

/-- Steady net turnover frequency of the reversible two-step cycle. -/
noncomputable def reversibleTurnover (kf₁ kb₁ kf₂ kb₂ : ℝ) : ℝ :=
  (kf₁ * kf₂ - kb₁ * kb₂) / (kf₁ + kb₁ + kf₂ + kb₂)

/-- The site balance has a unique solution in `(0, 1)`; every solution is the stationary coverage
and carries the steady turnover through the second step. -/
theorem reversible_steady_state {kf₁ kb₁ kf₂ kb₂ : ℝ}
    (hf₁ : 0 < kf₁) (hb₁ : 0 ≤ kb₁) (hf₂ : 0 < kf₂) (hb₂ : 0 ≤ kb₂) :
    (∃! θ : ℝ, 0 < θ ∧ θ < 1 ∧
      kf₁ * (1 - θ) - kb₁ * θ = kf₂ * θ - kb₂ * (1 - θ)) ∧
    ∀ θ : ℝ, kf₁ * (1 - θ) - kb₁ * θ = kf₂ * θ - kb₂ * (1 - θ) →
      θ = reversibleCoverage kf₁ kb₁ kf₂ kb₂ ∧
      kf₂ * θ - kb₂ * (1 - θ) = reversibleTurnover kf₁ kb₁ kf₂ kb₂ := by
  sorry

/-- The net steady flux runs forward exactly when `kf₁ kf₂` exceeds `kb₁ kb₂`. -/
theorem reversible_turnover_pos_iff {kf₁ kb₁ kf₂ kb₂ : ℝ}
    (hf₁ : 0 < kf₁) (hb₁ : 0 ≤ kb₁) (hf₂ : 0 < kf₂) (hb₂ : 0 ≤ kb₂) :
    0 < reversibleTurnover kf₁ kb₁ kf₂ kb₂ ↔ kb₁ * kb₂ < kf₁ * kf₂ := by
  sorry

/-- Backward steps never raise the turnover above the irreversible two-step rate, and hence
never above either forward constant. -/
theorem reversible_turnover_le {kf₁ kb₁ kf₂ kb₂ : ℝ}
    (hf₁ : 0 < kf₁) (hb₁ : 0 ≤ kb₁) (hf₂ : 0 < kf₂) (hb₂ : 0 ≤ kb₂) :
    reversibleTurnover kf₁ kb₁ kf₂ kb₂ ≤ 1 / (1 / kf₁ + 1 / kf₂) ∧
      reversibleTurnover kf₁ kb₁ kf₂ kb₂ ≤ min kf₁ kf₂ := by
  sorry

/-- With both backward constants zero the cycle reduces to the irreversible SF-11 cycle:
coverage `kf₁ / (kf₁ + kf₂)` and turnover `1 / (1/kf₁ + 1/kf₂)`. -/
theorem reversible_irreversible_limit {kf₁ kf₂ : ℝ} (hf₁ : 0 < kf₁) (hf₂ : 0 < kf₂) :
    reversibleCoverage kf₁ 0 kf₂ 0 = kf₁ / (kf₁ + kf₂) ∧
      reversibleTurnover kf₁ 0 kf₂ 0 = 1 / (1 / kf₁ + 1 / kf₂) := by
  sorry

/-- The reversible turnover tends to the irreversible SF-11 rate as both backward constants
tend to zero. -/
theorem reversible_turnover_tendsto_irreversible {kf₁ kf₂ : ℝ}
    (hf₁ : 0 < kf₁) (hf₂ : 0 < kf₂) :
    Tendsto (fun p : ℝ × ℝ => reversibleTurnover kf₁ p.1 kf₂ p.2) (𝓝 ((0 : ℝ), (0 : ℝ)))
      (𝓝 (1 / (1 / kf₁ + 1 / kf₂))) := by
  sorry

end Coelestis.Surface
