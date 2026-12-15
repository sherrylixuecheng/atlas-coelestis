import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Module 2: Englert–Greenberger–Yasin Scalar Complementarity Envelope (`V² + D² ≤ 1`)

Scalar probability-parameterized complementarity envelope for a two-path state
with path weights `p₁ + p₂ = 1` (`p₁, p₂ ≥ 0`) and coherence factor `γ ∈ [0, 1]`:
- Path imbalance / distinguishability parameter: `D = |p₁ - p₂|`
- Coherence fringe visibility envelope: `V = 2 * γ * √(p₁ * p₂)`
- **Pure-Coherence Equality (`englert_pure_equality`):** for `γ = 1`, `V² + D² = 1`.
- **Decohered Envelope Inequality (`englert_duality_bound`):** for `0 ≤ γ ≤ 1`, `V² + D² ≤ 1`.
-/

namespace DoubleSlitPhase

/-- Which-path distinguishability `D = |p₁ - p₂|`. -/
def distinguishability (p₁ p₂ : ℝ) : ℝ := |p₁ - p₂|

/-- Interference fringe visibility `V = 2 * γ * √(p₁ * p₂)`. -/
noncomputable def visibility (γ p₁ p₂ : ℝ) : ℝ := 2 * γ * Real.sqrt (p₁ * p₂)

/-- Pure-state complementarity equality (`γ = 1`): `V² + D² = 1` whenever `p₁ + p₂ = 1`, `p₁, p₂ ≥ 0`. -/
theorem englert_pure_equality {p₁ p₂ : ℝ} (h1 : 0 ≤ p₁) (h2 : 0 ≤ p₂) (hsum : p₁ + p₂ = 1) :
    (visibility 1 p₁ p₂) ^ 2 + (distinguishability p₁ p₂) ^ 2 = 1 := by
  unfold visibility distinguishability
  rw [sq_abs, mul_one, mul_pow, Real.sq_sqrt (mul_nonneg h1 h2)]
  nlinarith

/-- General Englert–Greenberger–Yasin Wave–Particle Duality Bound:
    `V² + D² ≤ 1` for all `0 ≤ γ ≤ 1` and `p₁ + p₂ = 1` (`p₁, p₂ ≥ 0`). -/
theorem englert_duality_bound {γ p₁ p₂ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (h1 : 0 ≤ p₁) (h2 : 0 ≤ p₂) (hsum : p₁ + p₂ = 1) :
    (visibility γ p₁ p₂) ^ 2 + (distinguishability p₁ p₂) ^ 2 ≤ 1 := by
  unfold visibility distinguishability
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg h1 h2)]
  have hγsq : γ ^ 2 ≤ 1 := by nlinarith
  have hprod : 0 ≤ 4 * (p₁ * p₂) := by nlinarith
  nlinarith

end DoubleSlitPhase
