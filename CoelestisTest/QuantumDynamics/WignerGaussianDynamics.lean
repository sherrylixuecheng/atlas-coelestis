import Coelestis.QuantumDynamics.WignerGaussianDynamics

/-!
# Tests for coherent states, the free packet and the first excited state (QD-13)

* Known answers: the coherent state with `a = 0` and the free packet agree at `t = 0` (both are
  the normalised ground state); the coherent-state Wigner function equals `1/π` on the classical
  orbit `(a cos t, -a sin t)`; the free-packet Wigner function equals `e^{-p²}/π` on the
  trajectory `x = pt`; `Ĥ (x e^{-x²/2})` at `x = 1` is `(3/2) e^{-1/2}`.
* Non-vacuity: the coherent path with `a = 1` exists and its Wigner function has nonzero time
  derivative; the excited state is nonzero and has `W(0,0) < 0`.
-/

set_option autoImplicit false

namespace CoelestisTest.QuantumDynamics.WignerGaussianDynamics

open SchwartzMap Polynomial Coelestis.QuantumDynamics

/-- Known answer: at `t = 0` the free packet is the coherent state with `a = 0`. -/
example (x : ℝ) : freeWave 0 x = coherentWave 0 0 x := by
  simp only [freeWave, coherentWave, Complex.ofReal_zero, mul_zero, add_zero, Complex.one_cpow,
    mul_one, zero_mul, Real.sin_zero, sub_zero, zero_pow two_ne_zero, zero_div]
  congr 1
  push_cast
  ring_nf

/-- Known answer: on the classical orbit the coherent-state Wigner function is `1/π`. -/
example (a : ℝ) (ψ : ℝ → 𝓢(ℝ, ℂ)) (hψ : ∀ t x, ψ t x = coherentWave a t x) (t : ℝ) :
    wigner 1 (ψ t) (a * Real.cos t) (-(a * Real.sin t)) = ((1 / Real.pi : ℝ) : ℂ) := by
  rw [wigner_coherent a ψ hψ]
  norm_num

/-- Known answer: on the trajectory `x = pt` the free-packet Wigner function is `e^{-p²}/π`. -/
example (ψ : ℝ → 𝓢(ℝ, ℂ)) (hψ : ∀ t x, ψ t x = freeWave t x) (t p : ℝ) :
    wigner 1 (ψ t) (p * t) p = ((Real.exp (-p ^ 2) / Real.pi : ℝ) : ℂ) := by
  rw [wigner_free ψ hψ]
  norm_num

/-- Non-vacuity: for `a = 1` the coherent path exists and its Wigner function moves. -/
example : ∃ ψ : ℝ → 𝓢(ℝ, ℂ), (∀ t x, ψ t x = coherentWave 1 t x) ∧
    deriv (fun s => wigner 1 (ψ s) (1 * Real.cos 0 + Real.sin 0) (Real.cos 0 - 1 * Real.sin 0))
      0 ≠ 0 := by
  obtain ⟨ψ, hψ⟩ := exists_coherent_path 1
  exact ⟨ψ, hψ, (wigner_coherent_not_stationary 1 one_ne_zero ψ hψ 0).2⟩

/-- Known answer: `Ĥ φ (1) = (3/2) e^{-1/2}` for the first excited state. -/
example (φ : 𝓢(ℝ, ℂ)) (hφ : ∀ x : ℝ, φ x = ((x * Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ)) :
    schrodingerHam 1 1 (C (1 / 2 : ℝ) * X ^ 2) φ 1 =
      (3 / 2 : ℂ) * ((Real.exp (-(1 : ℝ) / 2) : ℝ) : ℂ) := by
  rw [schrodingerHam_excited φ hφ, smul_apply, hφ, smul_eq_mul]
  norm_num

/-- Non-vacuity: the excited state is nonzero and its Wigner function is negative at the origin. -/
example : ∃ φ : 𝓢(ℝ, ℂ), φ ≠ 0 ∧ (wigner 1 φ 0 0).re < 0 := by
  obtain ⟨φ, hφ⟩ := exists_schwartz_excited
  refine ⟨φ, fun h => ?_, (wigner_excited_origin_neg φ hφ).1⟩
  have h1 := congrArg (fun f : 𝓢(ℝ, ℂ) => f 1) h
  simp only [hφ, zero_apply, one_mul] at h1
  exact (Real.exp_pos _).ne' (by exact_mod_cast h1)

end CoelestisTest.QuantumDynamics.WignerGaussianDynamics
