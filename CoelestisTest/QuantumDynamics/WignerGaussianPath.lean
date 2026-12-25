import Coelestis.QuantumDynamics.WignerGaussianPath

/-!
# Tests for Gaussian paths in Schwartz space (QD-13)

* Known answer: the Schwartz function `q(x) e^{-αx² + wx}` with `q = X + 1`, `α = w = 1` takes the
  value `2` at `x = 1`.
* Non-vacuity: the hypotheses of `gaussian_path_hasDeriv` hold together for the moving packet
  `e^{-x²/2 + sx}` (`α = 1/2`, `w(s) = s`, `λ = 1`), whose Schwartz-topology derivative
  `x e^{-x²/2 + tx}` is nonzero.
-/

set_option autoImplicit false

namespace CoelestisTest.QuantumDynamics.WignerGaussianPath

open SchwartzMap Filter Topology Polynomial Coelestis.QuantumDynamics

/-- Known answer: `(x + 1) e^{-x² + x}` equals `2` at `x = 1`. -/
example : ∃ φ : 𝓢(ℝ, ℂ), φ 1 = 2 := by
  obtain ⟨φ, hφ⟩ := exists_schwartz_poly_gaussian (X + C 1) 1 1 (by norm_num)
  refine ⟨φ, ?_⟩
  rw [hφ]
  simp only [eval_add, eval_X, eval_C, Complex.ofReal_one]
  norm_num

/-- Non-vacuity: the moving Gaussian `e^{-x²/2 + sx}` is differentiable in the Schwartz topology,
with the nonzero derivative `x e^{-x²/2 + tx}`. -/
example (t : ℝ) : ∃ ψ : ℝ → 𝓢(ℝ, ℂ), ∃ ψ' : 𝓢(ℝ, ℂ),
    Tendsto (fun s => (s - t)⁻¹ • (ψ s - ψ t)) (𝓝[≠] t) (𝓝 ψ') ∧ ψ' ≠ 0 := by
  choose ψ hψ using fun s : ℝ =>
    exists_schwartz_poly_gaussian (C 1) (1 / 2) (s : ℂ) (by norm_num)
  obtain ⟨ψ', hψ'⟩ := exists_schwartz_poly_gaussian X (1 / 2) (t : ℂ) (by norm_num)
  refine ⟨ψ, ψ', ?_, ?_⟩
  · refine gaussian_path_hasDeriv (fun _ => 1 / 2) (fun _ => 0) (fun _ => 0)
      (fun s => (s : ℂ)) (fun _ => 1) (fun _ => 0) (fun _ => 1)
      (fun s => hasDerivAt_const s _) (fun s => hasDerivAt_const s _) continuous_const
      (fun s => (hasDerivAt_id (s : ℂ)).comp_ofReal) (fun s => hasDerivAt_const s _)
      continuous_const (fun _ => by norm_num) t 0 (hasDerivAt_const t _) ψ
      (fun s x => by rw [hψ, eval_C]) ψ' (fun x => ?_)
    rw [hψ', eval_X]
    ring
  · intro h
    have h1 := congrArg (fun f : 𝓢(ℝ, ℂ) => f 1) h
    simp only [hψ', eval_X, Complex.ofReal_one, one_mul, zero_apply] at h1
    exact Complex.exp_ne_zero _ h1

end CoelestisTest.QuantumDynamics.WignerGaussianPath
