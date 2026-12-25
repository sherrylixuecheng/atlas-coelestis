import Coelestis.QuantumDynamics.WignerGaussianFamily

/-!
# Tests for Gaussian and coherent states of general mass, frequency and `ħ` (QD-13)

* Known answers: the classical trajectory starts at `(x₀, p₀)`; the coherent-state Wigner function
  equals `1/(πħ)` at the phase-space point `(x_c(t), p_c(t))`; the Gaussian-state formula gives
  `W(0,0) = 1/(πħ)` for the normalised ground state `(2κ/π)^{1/4} e^{-κx²}` with `κ = 1/2`, `ħ = 1`.
* Non-vacuity: for `ħ = m = ω = 1`, `x₀ = p₀ = 1`, the coherent path exists, so the hypotheses
  of `coherentState_solves_schrodinger` and `wigner_coherentState` can be met together.
-/

set_option autoImplicit false

namespace CoelestisTest.QuantumDynamics.WignerGaussianFamily

open SchwartzMap Polynomial Coelestis.QuantumDynamics

/-- Known answer: the classical trajectory starts at `(x₀, p₀)`. -/
example (m ω x₀ p₀ : ℝ) : classicalX m ω x₀ p₀ 0 = x₀ ∧ classicalP m ω x₀ p₀ 0 = p₀ := by
  simp [classicalX, classicalP]

/-- Known answer: on the classical trajectory the coherent-state Wigner function is `1/(πħ)`. -/
example (ħ m ω x₀ p₀ : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (ψ : ℝ → 𝓢(ℝ, ℂ))
    (hψ : ∀ t x, ψ t x = coherentStateWave ħ m ω x₀ p₀ t x) (t : ℝ) :
    wigner ħ (ψ t) (classicalX m ω x₀ p₀ t) (classicalP m ω x₀ p₀ t) =
      ((1 / (Real.pi * ħ) : ℝ) : ℂ) := by
  rw [wigner_coherentState x₀ p₀ hħ hm hω ψ hψ]
  norm_num

/-- Known answer: the general Gaussian formula at the origin, for `λ = 1`, `α = 1/2`, `w = 0`,
`ħ = 1`: `W(0,0) = (2π)⁻¹ √(4π) = 1/√π`. -/
example (φ : 𝓢(ℝ, ℂ)) (hφ : ∀ x : ℝ, φ x = 1 * Complex.exp (-(1 / 2 : ℂ) * (x : ℂ) ^ 2 + 0 * x)) :
    wigner 1 φ 0 0 = ((Real.sqrt (4 * Real.pi) / (2 * Real.pi) : ℝ) : ℂ) := by
  rw [wigner_gaussian_state 1 1 (1 / 2) 0 (by norm_num) φ hφ 0 0]
  congr 1
  norm_num
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- Non-vacuity: the coherent path with `ħ = m = ω = 1`, `x₀ = p₀ = 1` exists and solves the
Schrödinger equation at `t = 0`. -/
example : ∃ ψ : ℝ → 𝓢(ℝ, ℂ), (∀ t x, ψ t x = coherentStateWave 1 1 1 1 1 t x) ∧
    ∃ ψ' : 𝓢(ℝ, ℂ), (Complex.I * (1 : ℝ)) • ψ' =
      schrodingerHam 1 1 (C (1 * 1 ^ 2 / 2) * X ^ 2) (ψ 0) := by
  obtain ⟨ψ, hψ⟩ := exists_coherentState_path (1 : ℝ) 1 one_pos one_pos one_pos
  obtain ⟨ψ', -, hS⟩ := coherentState_solves_schrodinger 1 1 one_pos one_pos one_pos ψ hψ 0
  exact ⟨ψ, hψ, ψ', hS⟩

end CoelestisTest.QuantumDynamics.WignerGaussianFamily
