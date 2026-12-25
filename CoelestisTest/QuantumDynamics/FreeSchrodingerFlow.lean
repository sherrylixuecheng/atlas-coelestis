import Coelestis.QuantumDynamics.FreeSchrodingerFlow
import Coelestis.QuantumDynamics.WignerGaussianPath

/-!
# Tests for the free Schrödinger flow (QD-13)

* Known answers: `chirp 0 = 1`, `|chirp c ξ| = 1`, `chirp c 1 = e^{-ic}`; `U_0` is the identity on
  the Gaussian `e^{-x²/2}`.
* Non-vacuity: for `ħ = m = 1` and the Gaussian initial datum, the flow is differentiable in the
  Schwartz topology, solves the Schrödinger equation and its Wigner function obeys the free Moyal
  equation, so all hypotheses of `moyal_free_flow` can be met.
-/

set_option autoImplicit false

namespace CoelestisTest.QuantumDynamics.FreeSchrodingerFlow

open SchwartzMap Polynomial Coelestis.QuantumDynamics Filter Topology

/-- Known answer: `chirp 0 ξ = 1`. -/
example (ξ : ℝ) : chirp 0 ξ = 1 := by simp [chirp]

/-- Known answer: the chirp has modulus one. -/
example (c ξ : ℝ) : ‖chirp c ξ‖ = 1 := by
  rw [chirp, Complex.norm_exp_I_mul_ofReal]

/-- Known answer: `chirp c 1 = e^{-ic}`. -/
example (c : ℝ) : chirp c 1 = Complex.exp (-(Complex.I * c)) := by
  simp [chirp]

/-- Known answer: `U_0` fixes the Gaussian. -/
example (φ : 𝓢(ℝ, ℂ)) (hφ : ∀ x : ℝ, φ x = Complex.exp (-(x : ℂ) ^ 2 / 2)) (x : ℝ) :
    freeFlow 1 1 0 φ x = Complex.exp (-(x : ℂ) ^ 2 / 2) := by
  rw [freeFlow_zero, hφ]

/-- Non-vacuity: the Gaussian initial datum, `ħ = m = 1`. -/
example : ∃ φ : 𝓢(ℝ, ℂ), φ ≠ 0 ∧
    (∃ ψ' : 𝓢(ℝ, ℂ), Tendsto (fun s => (s - 0)⁻¹ • (freeFlow 1 1 s φ - freeFlow 1 1 0 φ))
      (𝓝[≠] 0) (𝓝 ψ') ∧ (Complex.I * (1 : ℝ)) • ψ' = schrodingerHam 1 1 0 (freeFlow 1 1 0 φ)) ∧
    ∀ x p : ℝ, HasDerivAt (fun s => wigner 1 (freeFlow 1 1 s φ) x p)
      (-((p / 1 : ℝ) : ℂ) * deriv (fun x' => wigner 1 (freeFlow 1 1 0 φ) x' p) x) 0 := by
  obtain ⟨φ, hφ⟩ := exists_schwartz_poly_gaussian 1 (1 / 2) 0 (by norm_num)
  refine ⟨φ, fun h => ?_, freeFlow_solves_schrodinger 1 1 one_ne_zero φ 0,
    fun x p => moyal_free_flow 1 1 one_pos one_ne_zero φ 0 x p⟩
  have h0 := congrArg (fun f : 𝓢(ℝ, ℂ) => f 0) h
  simp only [hφ, zero_apply, eval_one, one_mul] at h0
  simp at h0

end CoelestisTest.QuantumDynamics.FreeSchrodingerFlow
