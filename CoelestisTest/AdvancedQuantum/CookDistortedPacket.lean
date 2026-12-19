import Coelestis.AdvancedQuantum.CookDistortedPacket

open Coelestis.AdvancedQuantum
open scoped BoundedContinuousFunction

example (right : Bool) (k x : ℝ) : ‖cookPlaneWave right k x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

example (right : Bool) : ∃ u : ℝ → ℝ →ᵇ ℂ, ∀ k, 1 ≤ k →
    (∀ x, u k x = cookPlaneWave right k x) ∧ ‖u k‖ ≤ 1 := by
  simpa [cookInteraction] using cook_distorted_family
    (V := fun _ => 0) (by simp) (a := 1) zero_lt_one (by simp) right
