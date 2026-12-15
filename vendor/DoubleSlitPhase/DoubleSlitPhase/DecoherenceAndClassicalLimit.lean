import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import DoubleSlitPhase.PhasorSuperpositionAndBornRule

/-!
# Module 3: Phase Decoherence & Classical Particle Limit

Formalizes partially coherent double-slit intensity:
`decoheredIntensity γ A₁ A₂ Δφ = A₁² + A₂² + 2 * γ * A₁ * A₂ * cos(Δφ)`
proving:
1. Exponential decoherence `γ(τ) = exp(-τ / τ_d)` lies in `(0, 1]` for `τ ≥ 0, τ_d > 0`.
2. At `γ = 0` (full which-path decoherence), interference vanishes identically:
   `decoheredIntensity 0 A₁ A₂ Δφ = A₁² + A₂²` (classical particle sum).
3. At `γ = 1` (pure coherence), `decoheredIntensity 1 A₁ A₂ Δφ = bornIntensity A₁ A₂ Δφ`.
-/

namespace DoubleSlitPhase

noncomputable def decoheredIntensity (γ A₁ A₂ Δφ : ℝ) : ℝ :=
  A₁ ^ 2 + A₂ ^ 2 + 2 * γ * A₁ * A₂ * Real.cos Δφ

theorem decoheredIntensity_classical (A₁ A₂ Δφ : ℝ) :
    decoheredIntensity 0 A₁ A₂ Δφ = A₁ ^ 2 + A₂ ^ 2 := by
  simp [decoheredIntensity]

theorem decoheredIntensity_pure (A₁ A₂ Δφ : ℝ) :
    decoheredIntensity 1 A₁ A₂ Δφ = bornIntensity A₁ A₂ Δφ := by
  simp [decoheredIntensity, bornIntensity]

theorem exp_decoherence_bounds {τ τ_d : ℝ} (hτ : 0 ≤ τ) (hd : 0 < τ_d) :
    0 < Real.exp (-τ / τ_d) ∧ Real.exp (-τ / τ_d) ≤ 1 := by
  constructor
  · exact Real.exp_pos _
  · rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hd)

end DoubleSlitPhase
