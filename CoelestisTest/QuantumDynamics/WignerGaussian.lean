import Coelestis.QuantumDynamics.WignerGaussian

/-!
# Tests for stationary states and the oscillator ground state (QD-13)

* Known answers: the Gaussian Wigner function at the origin is `1/√π`; a global phase does not
  change the Wigner function; the Gaussian takes the value `1` at the origin (so it is not the zero
  state).
* Non-vacuity: the stationary path `e^{-it/2} φ` of the oscillator ground state satisfies both
  hypotheses of `moyal_evolution_wigner`, which therefore applies to a nonzero solution.
-/

set_option autoImplicit false

namespace CoelestisTest.QuantumDynamics.WignerGaussian

open SchwartzMap Filter Topology Polynomial Coelestis.QuantumDynamics

/-- Known answer: `W(0, 0) = 1/√π` for `φ = e^{-x²/2}` and `ħ = 1`. -/
example (φ : 𝓢(ℝ, ℂ)) (hφ : ∀ x : ℝ, φ x = ((Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ)) :
    wigner 1 φ 0 0 = (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) := by
  rw [wigner_gaussian φ hφ]
  norm_num

/-- Known answer: a global phase leaves the Wigner function unchanged. -/
example (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x p : ℝ) : wigner ħ (Complex.I • ψ) x p = wigner ħ ψ x p := by
  rw [wigner_smul]
  simp

/-- Known answer: the Gaussian witness is `1` at the origin, so it is a nonzero state. -/
example : ∃ φ : 𝓢(ℝ, ℂ), φ 0 = 1 ∧ φ ≠ 0 := by
  obtain ⟨φ, hφ⟩ := exists_schwartz_gaussian
  refine ⟨φ, by simp [hφ], fun h => ?_⟩
  have h0 := hφ 0
  rw [h] at h0
  simp at h0

/-- Non-vacuity: the Moyal evolution theorem applies to the nonzero stationary solution
`ψ_t = e^{-it/2} φ` of the harmonic oscillator (`ħ = m = 1`, `V = x²/2`). -/
example (t x p : ℝ) : ∃ φ : 𝓢(ℝ, ℂ), φ ≠ 0 ∧
    HasDerivAt (fun s => wigner 1
        (Complex.exp (-(Complex.I * (((1 / 2 : ℝ) * s / 1 : ℝ) : ℂ))) • φ) x p)
      (-((p / 1 : ℝ) : ℂ) * deriv (fun x' => wigner 1
          (Complex.exp (-(Complex.I * (((1 / 2 : ℝ) * t / 1 : ℝ) : ℂ))) • φ) x' p) x +
        ∑ j ∈ Finset.range ((C (1 / 2 : ℝ) * X ^ 2).natDegree + 1),
          (((hasseDeriv (2 * j + 1) (C (1 / 2 : ℝ) * X ^ 2)).eval x *
              (-((1 : ℝ) ^ 2 / 4)) ^ j : ℝ) : ℂ) *
            iteratedDeriv (2 * j + 1) (fun p' => wigner 1
              (Complex.exp (-(Complex.I * (((1 / 2 : ℝ) * t / 1 : ℝ) : ℂ))) • φ) x p') p) t := by
  obtain ⟨φ, hφ⟩ := exists_schwartz_gaussian
  have hEig : schrodingerHam 1 1 (C (1 / 2 : ℝ) * X ^ 2) φ = (((1 / 2 : ℝ)) : ℂ) • φ := by
    rw [schrodingerHam_gaussian φ hφ]; push_cast; rfl
  obtain ⟨hDeriv, hSchr⟩ :=
    stationary_solves_schrodinger 1 1 one_ne_zero (C (1 / 2 : ℝ) * X ^ 2) (1 / 2) φ hEig t
  refine ⟨φ, fun h => ?_, moyal_evolution_wigner 1 1 one_pos one_ne_zero _
    (fun s => Complex.exp (-(Complex.I * (((1 / 2 : ℝ) * s / 1 : ℝ) : ℂ))) • φ)
    (fun s => (-(Complex.I * (((1 / 2 : ℝ) / 1 : ℝ) : ℂ)) *
      Complex.exp (-(Complex.I * (((1 / 2 : ℝ) * s / 1 : ℝ) : ℂ)))) • φ) t hDeriv hSchr x p⟩
  have h0 := hφ 0
  rw [h] at h0
  simp at h0

end CoelestisTest.QuantumDynamics.WignerGaussian
