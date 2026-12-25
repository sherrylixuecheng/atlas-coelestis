import Coelestis.QuantumFieldTheory.GellMannLowSwitching

/-! Tests for the endpoint Gell-Mann–Low switching identity (QF-31). -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory.GellMannLowSwitchingTest

open Coelestis.QuantumFieldTheory

/-- Exact solution of `i ψ' = (1 + eᵗ) ψ` on `ℂ`, i.e. free Hamiltonian `H₀ = 1`,
interaction `W = 1`, reference energy `E₀ = 0` and ramp rate `ε = 1`:
`ψ t = exp (-i (t + eᵗ))`. -/
noncomputable def ψ (t : ℝ) : ℂ := Complex.exp (-Complex.I * ((t + Real.exp t : ℝ) : ℂ))

noncomputable def dψ (t : ℝ) : ℂ := -Complex.I * ((1 + Real.exp t : ℝ) : ℂ) * ψ t

lemma hasDerivAt_ψ (t : ℝ) : HasDerivAt ψ (dψ t) t := by
  have hInner : HasDerivAt (fun y : ℝ => -Complex.I * ((y + Real.exp y : ℝ) : ℂ))
      (-Complex.I * ((1 + Real.exp t : ℝ) : ℂ)) t :=
    (((hasDerivAt_id t).add (Real.hasDerivAt_exp t)).ofReal_comp).const_mul (-Complex.I)
  have h := hInner.cexp
  rw [dψ, mul_comm]
  exact h

/-- The Schrödinger equation holds at the time `log 2` (coupling `g = 2`). -/
lemma schrodinger :
    Complex.I • dψ (Real.log 2 / 1) =
      (1 : ℂ →L[ℂ] ℂ) (ψ (Real.log 2 / 1)) +
        (↑(Real.exp (1 * (Real.log 2 / 1))) : ℂ) • (1 : ℂ →L[ℂ] ℂ) (ψ (Real.log 2 / 1)) -
        (0 : ℂ) • ψ (Real.log 2 / 1) := by
  simp only [dψ, smul_eq_mul, one_apply_eq_self, zero_mul, sub_zero]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Witness with nonzero `H₀ = W = 1` and the explicit nonconstant solution at
coupling `g = 2`. Known answer: the coupling derivative of `ψ (log g)` at `g = 2` is
`ψ'(log 2) / 2 = -(3/2) i ψ(log 2)`, and the identity recovers exactly this value. -/
example : ∃ d : ℂ, HasDerivAt (fun x : ℝ => ψ (Real.log x / 1)) d 2 ∧
    d = -(3 / 2 : ℂ) * Complex.I * ψ (Real.log 2 / 1) := by
  obtain ⟨d, hd, hEq⟩ := gellMannLow_switching_identity (V := ℂ) 1 1 0 1 one_pos ψ dψ 2
    (by norm_num) (hasDerivAt_ψ _) schrodinger
  refine ⟨d, hd, ?_⟩
  simp only [smul_eq_mul, one_apply_eq_self, zero_mul, sub_zero] at hEq
  push_cast at hEq
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (-(1 / 2 : ℂ) * Complex.I) * hEq + d * hI

end Coelestis.QuantumFieldTheory.GellMannLowSwitchingTest
