import Coelestis.QuantumDynamics.MagnusResonantOffDiagonal

/-!
# Tests for QD-11 · half-turn logarithm obstruction

**Known answers.** The relative-phase integral `∫₀¹ e^{2iθt} dt` equals `1` at `θ = 0` and
`2i/π` at the quarter turn `θ = π/2` (it is `(e^{iπ} − 1)/(iπ)`).

**Witnesses.** `magnus_phase_resonance` at the windings `k = 1` and `k = −2`, and the
obstruction for the nonzero target entry `w = 2 + i`.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics.MagnusResonantOffDiagonalTest

open Coelestis.QuantumDynamics

/-- **Known answer.** No phase: the integral of `1` over `[0, 1]`. -/
example : magnusRelativePhaseIntegral 0 = 1 := by
  simp [magnusRelativePhaseIntegral]

/-- **Known answer.** Quarter turn: `(e^{iπ} − 1)/(iπ) = 2i/π`. -/
example : magnusRelativePhaseIntegral (Real.pi / 2) = 2 * Complex.I / Real.pi := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hc : (2 * ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Real.pi * Complex.I := by
    push_cast; ring
  rw [magnusRelativePhaseIntegral, hc,
    integral_exp_mul_complex (mul_ne_zero hpi Complex.I_ne_zero)]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero]
  rw [Complex.exp_pi_mul_I,
    div_eq_div_iff (mul_ne_zero hpi Complex.I_ne_zero) hpi]
  linear_combination (-2 * (Real.pi : ℂ)) * Complex.I_sq

/-- **Witness.** Resonance at one and at minus two half-turn windings. -/
example : magnusRelativePhaseIntegral ((1 : ℤ) * Real.pi) = 0 ∧
    magnusRelativePhaseIntegral ((-2 : ℤ) * Real.pi) = 0 :=
  ⟨magnus_phase_resonance 1 one_ne_zero, magnus_phase_resonance (-2) (by norm_num)⟩

/-- **Witness.** No coupling produces the off-diagonal entry `2 + i` at the half turn. -/
example : ¬ ∃ b : ℂ, b * magnusRelativePhaseIntegral Real.pi = 2 + Complex.I :=
  magnus_resonant_entry_obstruction (2 + Complex.I) (by
    intro h; have := congrArg Complex.re h; norm_num at this)

end Coelestis.QuantumDynamics.MagnusResonantOffDiagonalTest
