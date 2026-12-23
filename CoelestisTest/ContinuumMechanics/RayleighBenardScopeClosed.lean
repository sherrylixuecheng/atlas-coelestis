import Coelestis.ContinuumMechanics.RayleighBenardScopeClosed
set_option autoImplicit false
namespace CoelestisTest.ContinuumMechanics
open Coelestis.ContinuumMechanics
example : 0 < Real.pi / Real.sqrt 2 := by positivity
example := rayleigh_benard_scope_closed_critical
end CoelestisTest.ContinuumMechanics

namespace CoelestisTest.ContinuumMechanics
open Coelestis.ContinuumMechanics
example :
    (Real.pi / Real.sqrt 2) ^ 2 + ((1 : ℝ) * Real.pi) ^ 2 > 0 := by positivity
example :
    ((Real.pi / Real.sqrt 2) ^ 2 + ((1 : ℝ) * Real.pi) ^ 2) ^ 3 /
      (Real.pi / Real.sqrt 2) ^ 2 = 27 * Real.pi ^ 4 / 4 := by
  exact rayleigh_benard_free_free_neutral_minimum.2
example : rayleighBenardSine 1 1 (1 / 2) = 1 := by
  rw [rayleighBenardSine, show ((1 : ℕ) : ℝ) * Real.pi * (1 / 2) = Real.pi / 2 by
    push_cast; ring, Real.sin_pi_div_two, mul_one]
end CoelestisTest.ContinuumMechanics

/-! ### The critical sine mode with explicit amplitudes

At `k = π/√2` the mode factor is `q = k² + π² = 3π²/2`. The pair `w = 3π²/2`, `θ = 1`
(nonzero, nonconstant profiles `w sin πz`, `θ sin πz`) solves both stationary equations for every
height `z` at `Ra = 27π⁴/4`, and satisfies the free-free plate conditions. Below onset, at
`Ra = 0`, the same equations force `w = 0`. -/

namespace CoelestisTest.ContinuumMechanics
open Coelestis.ContinuumMechanics

theorem rb_k_sq : (Real.pi / Real.sqrt 2) ^ 2 = Real.pi ^ 2 / 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]

/-- Known answer: the mode factor at the critical wavenumber is `3π²/2`. -/
theorem rb_q_crit :
    (Real.pi / Real.sqrt 2) ^ 2 + (((1 : ℕ) : ℝ) * Real.pi) ^ 2 = 3 * Real.pi ^ 2 / 2 := by
  rw [rb_k_sq]; push_cast; ring

/-- Witness: the explicit amplitudes `w = 3π²/2`, `θ = 1` solve the stationary equations. -/
theorem rb_explicit_mode (z : ℝ) :
    rayleighBenardVertical (Real.pi / Real.sqrt 2) (rayleighBenardVertical (Real.pi / Real.sqrt 2)
        (rayleighBenardSine 1 (3 * Real.pi ^ 2 / 2))) z =
      27 * Real.pi ^ 4 / 4 * (Real.pi / Real.sqrt 2) ^ 2 * rayleighBenardSine 1 1 z ∧
    -rayleighBenardVertical (Real.pi / Real.sqrt 2) (rayleighBenardSine 1 1) z =
      rayleighBenardSine 1 (3 * Real.pi ^ 2 / 2) z := by
  refine (rayleigh_benard_sine_mode_iff 1 (by norm_num) (Real.pi / Real.sqrt 2)
    (27 * Real.pi ^ 4 / 4) (3 * Real.pi ^ 2 / 2) 1).2 ?_ z
  show (_ : ℝ) ^ 2 * _ = _ ∧ _
  rw [rb_q_crit, rb_k_sq]
  constructor <;> ring

/-- The explicit mode is nonzero and meets the free-free plate conditions. -/
example :
    (3 * Real.pi ^ 2 / 2 : ℝ) ≠ 0 ∧
      rayleighBenardSine 1 (3 * Real.pi ^ 2 / 2) 0 = 0 ∧
      rayleighBenardSine 1 (3 * Real.pi ^ 2 / 2) 1 = 0 ∧
      deriv (deriv (rayleighBenardSine 1 (3 * Real.pi ^ 2 / 2))) 0 = 0 ∧
      deriv (deriv (rayleighBenardSine 1 (3 * Real.pi ^ 2 / 2))) 1 = 0 :=
  ⟨by positivity, rayleigh_benard_sine_plate_conditions 1 _⟩

/-- Known answer: the vertical velocity profile peaks at mid-layer with value `3π²/2`. -/
example : rayleighBenardSine 1 (3 * Real.pi ^ 2 / 2) (1 / 2) = 3 * Real.pi ^ 2 / 2 := by
  rw [rayleighBenardSine, show ((1 : ℕ) : ℝ) * Real.pi * (1 / 2) = Real.pi / 2 by
    push_cast; ring, Real.sin_pi_div_two, mul_one]

/-- Known answer (no convection without heating): at `Ra = 0` the fundamental-mode equations force
`w = 0`. -/
example (w θ : ℝ)
    (h : ∀ z : ℝ,
      rayleighBenardVertical (Real.pi / Real.sqrt 2) (rayleighBenardVertical
          (Real.pi / Real.sqrt 2) (rayleighBenardSine 1 w)) z =
        0 * (Real.pi / Real.sqrt 2) ^ 2 * rayleighBenardSine 1 θ z ∧
      -rayleighBenardVertical (Real.pi / Real.sqrt 2) (rayleighBenardSine 1 θ) z =
        rayleighBenardSine 1 w z) : w = 0 := by
  have h' := (rayleigh_benard_sine_mode_iff 1 (by norm_num) (Real.pi / Real.sqrt 2) 0 w θ).1 h
  rw [rb_q_crit] at h'
  have hq : (3 * Real.pi ^ 2 / 2) ^ 2 ≠ 0 := by positivity
  have := h'.1
  simp only [zero_mul] at this
  exact (mul_eq_zero.mp this).resolve_left hq

end CoelestisTest.ContinuumMechanics
