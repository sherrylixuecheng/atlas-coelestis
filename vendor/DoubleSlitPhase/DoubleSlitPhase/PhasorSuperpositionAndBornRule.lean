import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Module 1: Two-Slit Real-Envelope Superposition Law

Scalar trigonometric phase-envelope formalization (see Module 9
`HilbertSpacePauliTsirelsonAndMarginals.lean` for the complex Hilbert-space
`ℂⁿ` inner-product Born identity `‖ψ₁ + ψ₂‖²`):
1. `bornIntensity A₁ A₂ Δφ = A₁^2 + A₂^2 + 2 * A₁ * A₂ * Real.cos Δφ`
2. Exact envelope bounds: `(A₁ - A₂)^2 ≤ bornIntensity A₁ A₂ Δφ ≤ (A₁ + A₂)^2` (for `A₁, A₂ ≥ 0`)
3. Constructive maximum at `Δφ = 0`: `bornIntensity A₁ A₂ 0 = (A₁ + A₂)^2`
4. Exact destructive cancellation at `Δφ = π` for equal slits: `bornIntensity A A π = 0`.
-/

namespace DoubleSlitPhase

/-- Born interference intensity `|A₁ e^{iφ₁} + A₂ e^{iφ₂}|² = A₁² + A₂² + 2 A₁ A₂ cos(Δφ)`. -/
noncomputable def bornIntensity (A₁ A₂ Δφ : ℝ) : ℝ :=
  A₁ ^ 2 + A₂ ^ 2 + 2 * A₁ * A₂ * Real.cos Δφ

theorem bornIntensity_bounds {A₁ A₂ : ℝ} (h1 : 0 ≤ A₁) (h2 : 0 ≤ A₂) (Δφ : ℝ) :
    (A₁ - A₂) ^ 2 ≤ bornIntensity A₁ A₂ Δφ ∧ bornIntensity A₁ A₂ Δφ ≤ (A₁ + A₂) ^ 2 := by
  unfold bornIntensity
  have hcos := Real.neg_one_le_cos Δφ
  have hcos2 := Real.cos_le_one Δφ
  have hprod : 0 ≤ 2 * A₁ * A₂ := by nlinarith
  constructor <;> nlinarith

theorem bornIntensity_constructive (A₁ A₂ : ℝ) :
    bornIntensity A₁ A₂ 0 = (A₁ + A₂) ^ 2 := by
  unfold bornIntensity
  rw [Real.cos_zero]
  ring

theorem bornIntensity_destructive_equal (A : ℝ) :
    bornIntensity A A Real.pi = 0 := by
  unfold bornIntensity
  rw [Real.cos_pi]
  ring

end DoubleSlitPhase
