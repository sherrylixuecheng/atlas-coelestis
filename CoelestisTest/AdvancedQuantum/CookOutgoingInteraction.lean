import Coelestis.AdvancedQuantum.CookOutgoingInteraction

open Coelestis.AdvancedQuantum
open scoped BoundedContinuousFunction

example (u : ℝ →ᵇ ℂ) (k x : ℝ) : cookInteraction (fun _ => 0) k u x = 0 := by
  simp [cookInteraction]

example (φ : ℝ →ᵇ ℂ) :
    ∃! u : ℝ →ᵇ ℂ, ∀ x, u x = φ x + cookInteraction (fun _ => 0) 1 u x :=
  cook_outgoing_solution (by simp) zero_lt_one le_rfl (by simp) φ

example (x y : ℝ) : ‖cookOutgoing Real.pi x y‖ = 1 := by
  rw [cook_outgoing_norm Real.pi_pos, div_self Real.pi_ne_zero]
