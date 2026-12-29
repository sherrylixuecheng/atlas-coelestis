import Coelestis.ClassicalMechanics.BertrandAmplitudeExpansion

/-!
# Tests for CM-11 · Bertrand condition from closure at finite amplitude

1. **Known answer, harmonic law** (`p = 1`, `β = 2`, `J(u) = u⁻³`, `α₂ = 6`, `α₃ = -10`): the
   Lindstedt–Poincaré corrections are `x₂ = 3/4 - cos 2φ / 4` and `x₃ = cos 3φ / 8` with
   `ω₂ = 0`; they satisfy the order-`ε²` and order-`ε³` equations, and
   `lindstedt_third_order_frequency` returns `24 β³ ω₂ = -(10 α₂² + 9 β² α₃) = 0`.
2. **Non-vacuity, Kepler law** (`p = -2`, `β = 1`, `J ≡ 1`): `x₂ = x₃ = 0`, `ω₂ = 0`,
   `Ω ≡ 1` satisfy every hypothesis of `bertrand_exponent_of_amplitude_closure` together.
-/

namespace Coelestis.ClassicalMechanics.Test

open Coelestis.ClassicalMechanics Filter Topology Asymptotics

example : 24 * (2 : ℝ) ^ 3 * 0 = -(10 * 6 ^ 2 + 9 * 2 ^ 2 * (-10)) := by
  refine lindstedt_third_order_frequency (β := 2) (ω₂ := 0) (α₂ := 6) (α₃ := -10) (by norm_num)
    (x₂ := fun φ => 3 / 4 - Real.cos (2 * φ) / 4) (x₂' := fun φ => Real.sin (2 * φ) / 2)
    (x₂'' := fun φ => Real.cos (2 * φ))
    (x₃ := fun φ => Real.cos (3 * φ) / 8) (x₃' := fun φ => -(3 * Real.sin (3 * φ) / 8))
    (x₃'' := fun φ => -(9 * Real.cos (3 * φ) / 8)) ?_ ?_ (by fun_prop) ?_ ?_ (by fun_prop)
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro φ
    have h := (((hasDerivAt_id φ).const_mul 2).cos.div_const 4).const_sub (3 / 4)
    exact h.congr_deriv (by simp; ring)
  · intro φ
    have h := ((hasDerivAt_id φ).const_mul 2).sin.div_const 2
    exact h.congr_deriv (by simp)
  · intro φ
    have h := ((hasDerivAt_id φ).const_mul 3).cos.div_const 8
    exact h.congr_deriv (by simp; ring)
  · intro φ
    have h := (((hasDerivAt_id φ).const_mul 3).sin.const_mul 3).div_const 8 |>.neg
    exact h.congr_deriv (by simp; ring)
  · intro φ
    simp only
    rw [show 2 * (φ + 2 * Real.pi) = 2 * φ + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi]
  · intro φ
    simp only
    rw [show 2 * (φ + 2 * Real.pi) = 2 * φ + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi]
  · intro φ
    simp only
    rw [show 3 * (φ + 2 * Real.pi) = 3 * φ + (3 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi]
  · intro φ
    simp only
    rw [show 3 * (φ + 2 * Real.pi) = 3 * φ + (3 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi]
  · intro φ
    rw [Real.cos_two_mul]
    ring
  · intro φ
    rw [Real.cos_two_mul, Real.cos_three_mul]
    ring

example : (-2 : ℝ) = -2 ∨ (-2 : ℝ) = 1 := by
  refine bertrand_exponent_of_amplitude_closure (p := -2) (β := 1) (ω₂ := 0) (δ := 1)
    (Ω := fun _ => 1) (by norm_num) (by norm_num)
    (x₂ := fun _ => 0) (x₂' := fun _ => 0) (x₂'' := fun _ => 0)
    (x₃ := fun _ => 0) (x₃' := fun _ => 0) (x₃'' := fun _ => 0)
    (fun φ => hasDerivAt_const φ 0) (fun φ => hasDerivAt_const φ 0) continuous_const
    (fun φ => hasDerivAt_const φ 0) (fun φ => hasDerivAt_const φ 0) continuous_const
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_ one_pos continuousOn_const
    (fun _ _ => one_pos) ?_ ?_
  · intro φ
    refine (isLittleO_zero (fun ε : ℝ => ε ^ 3) (𝓝 0)).congr (fun ε => ?_) (fun _ => rfl)
    norm_num
  · intro ε _
    exact ⟨1, by simp⟩
  · simp
