import Coelestis.QuantumDynamics.WignerSqueezed

/-!
# Tests for squeezed oscillator states (QD-13)

* Known answers: `B(0) = κ`; for `ħ = m = ω = 1` and `β = 2` the Wigner function at `(1, 0)`
  is `e^{-4}/π` at `t = 0` and `e^{-1/4}/π` at `t = π/2`: the squeezing ellipse has rotated by a
  quarter turn.
* Non-vacuity: for `ħ = m = ω = 1` and `β = 2` (a genuinely squeezed state, `β ≠ κ = 1/2`) the
  path exists and solves the Schrödinger equation, so all hypotheses can be met together.
-/

set_option autoImplicit false

namespace CoelestisTest.QuantumDynamics.WignerSqueezed

open SchwartzMap Polynomial Coelestis.QuantumDynamics

/-- Known answer: `B(0) = κ`. -/
example (κ β ω : ℝ) : squeezeB κ β ω 0 = κ := by
  simp only [squeezeB, squeezeE, mul_zero, Complex.ofReal_zero, Complex.exp_zero, neg_zero]
  push_cast
  ring

/-- Known answer: at `t = 0`, `W(1, 0) = e^{-4}/π`. -/
example (ψ : ℝ → 𝓢(ℝ, ℂ)) (hψ : ∀ t x, ψ t x = squeezedWave 1 1 1 2 t x) :
    wigner 1 (ψ 0) 1 0 = ((Real.exp (-4) / Real.pi : ℝ) : ℂ) := by
  rw [wigner_squeezed one_pos one_pos one_pos two_pos ψ hψ]
  norm_num

/-- Known answer: at `t = π/2`, `W(1, 0) = e^{-1/4}/π`. -/
example (ψ : ℝ → 𝓢(ℝ, ℂ)) (hψ : ∀ t x, ψ t x = squeezedWave 1 1 1 2 t x) :
    wigner 1 (ψ (Real.pi / 2)) 1 0 = ((Real.exp (-(1 / 4)) / Real.pi : ℝ) : ℂ) := by
  rw [wigner_squeezed one_pos one_pos one_pos two_pos ψ hψ]
  norm_num

/-- Non-vacuity: the squeezed path with `β = 2` exists and solves the Schrödinger equation. -/
example : ∃ ψ : ℝ → 𝓢(ℝ, ℂ), (∀ t x, ψ t x = squeezedWave 1 1 1 2 t x) ∧
    ∃ ψ' : 𝓢(ℝ, ℂ), (Complex.I * (1 : ℝ)) • ψ' =
      schrodingerHam 1 1 (C (1 * 1 ^ 2 / 2) * X ^ 2) (ψ 0) := by
  obtain ⟨ψ, hψ⟩ := exists_squeezed_path (ħ := 1) (m := 1) (ω := 1) one_pos one_pos one_pos two_pos
  obtain ⟨ψ', -, hS⟩ := squeezed_solves_schrodinger one_pos one_pos one_pos two_pos ψ hψ 0
  exact ⟨ψ, hψ, ψ', hS⟩

end CoelestisTest.QuantumDynamics.WignerSqueezed
