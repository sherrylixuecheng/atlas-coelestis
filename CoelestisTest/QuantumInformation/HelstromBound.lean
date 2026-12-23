import Coelestis.QuantumInformation.HelstromBound

/-!
# Helstrom bound (tests)

Orthogonal qubit states `ρ₀ = diag(1, 0)`, `ρ₁ = diag(0, 1)` with equal priors.
Known answers: `Δ = ½ ρ₀ − ½ ρ₁ = diag(½, −½)`, the Helstrom projector of `diag(½, −½)` is
`diag(1, 0)`, `D(ρ₀, ρ₁) = 1`, and the optimal success probability is `1` (perfect
discrimination), attained by `M₀ = diag(1, 0)`. Non-vacuity: the hypotheses of
`helstrom_attained` hold together for this pair, and `helstrom_upper` applies to an arbitrary
qubit effect.
-/

namespace Coelestis.QuantumInformation

open QIT Matrix
open scoped ComplexOrder MatrixOrder

noncomputable section

/-- A diagonal qubit density matrix `diag(p₀, p₁)`. -/
private def helstromTestDiag (p : Fin 2 → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : p 0 + p 1 = 1) :
    State (Fin 2) where
  matrix := diagonal (fun i => (p i : ℂ))
  pos := Matrix.PosSemidef.diagonal (by
    intro i
    exact Complex.zero_le_real.mpr (hp i))
  trace_eq_one := by
    rw [Matrix.trace_diagonal, Fin.sum_univ_two]
    exact_mod_cast hp1

/-- `ρ₀ = diag(1, 0)`. -/
private def helstromTestRho0 : State (Fin 2) :=
  helstromTestDiag ![1, 0] (by intro i; fin_cases i <;> norm_num) (by norm_num)

/-- `ρ₁ = diag(0, 1)`. -/
private def helstromTestRho1 : State (Fin 2) :=
  helstromTestDiag ![0, 1] (by intro i; fin_cases i <;> norm_num) (by norm_num)

private theorem helstromTest_one_unitary : (1 : CMatrix (Fin 2))ᴴ * 1 = 1 := by simp

private theorem helstromTest_rho0_eq :
    helstromTestRho0.matrix = (1 : CMatrix (Fin 2)) *
      diagonal (fun i => ((![1, 0] : Fin 2 → ℝ) i : ℂ)) * (1 : CMatrix (Fin 2))ᴴ := by
  simp [helstromTestRho0, helstromTestDiag]

private theorem helstromTest_rho1_eq :
    helstromTestRho1.matrix = (1 : CMatrix (Fin 2)) *
      diagonal (fun i => ((![0, 1] : Fin 2 → ℝ) i : ℂ)) * (1 : CMatrix (Fin 2))ᴴ := by
  simp [helstromTestRho1, helstromTestDiag]

/-- Known answer: `D(diag(1, 0), diag(0, 1)) = 1`. -/
private theorem helstromTest_traceDistance : fvdgTraceDistance helstromTestRho0 helstromTestRho1 = 1 := by
  rw [fvdg_commuting_traceDistance _ _ _ helstromTest_one_unitary _ _ helstromTest_rho0_eq
    helstromTest_rho1_eq]
  norm_num [Fin.sum_univ_two]

/-- Known answer: `Δ = ½ diag(1, 0) − ½ diag(0, 1) = diag(½, −½)`. -/
private theorem helstromTest_delta_eq :
    helstromDelta (1 / 2) (1 / 2) helstromTestRho0 helstromTestRho1 =
      (1 : CMatrix (Fin 2)) * diagonal (fun i => ((![1 / 2, -1 / 2] : Fin 2 → ℝ) i : ℂ)) *
        (1 : CMatrix (Fin 2))ᴴ := by
  simp only [helstromDelta, helstromTestRho0, helstromTestRho1, helstromTestDiag,
    Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal_apply]

/-- Known answer for the definition: the Helstrom projector of `diag(½, −½)` is `diag(1, 0)`. -/
private theorem helstromTest_projector :
    helstromProjector (1 : CMatrix (Fin 2)) (![1 / 2, -1 / 2] : Fin 2 → ℝ) =
      diagonal ![1, 0] := by
  simp only [helstromProjector, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  congr 1
  funext i
  fin_cases i <;> norm_num

/-- Non-vacuity of `helstrom_attained` and a known answer: `M₀ = diag(1, 0)` discriminates
the orthogonal pair with certainty. -/
example :
    helstromScore (1 / 2) (1 / 2) helstromTestRho0 helstromTestRho1 (diagonal ![1, 0]) = 1 := by
  have h := (helstrom_attained (1 / 2) (1 / 2) helstromTestRho0 helstromTestRho1 (by norm_num)
    1 helstromTest_one_unitary (![1 / 2, -1 / 2] : Fin 2 → ℝ) helstromTest_delta_eq).2.2.2
  rw [helstromTest_projector, helstrom_traceNorm_equal_priors, helstromTest_traceDistance] at h
  rw [h]
  norm_num

/-- Known answer: for orthogonal states with equal priors the optimum is `1`. -/
example : IsGreatest {s : ℝ | ∃ M0 : CMatrix (Fin 2), M0.PosSemidef ∧ (1 - M0).PosSemidef ∧
    s = helstromScore (1 / 2) (1 / 2) helstromTestRho0 helstromTestRho1 M0} 1 := by
  have h := helstrom_equal_priors helstromTestRho0 helstromTestRho1
  have hval : (1 / 2 : ℝ) * (1 + fvdgTraceDistance helstromTestRho0 helstromTestRho1) = 1 := by
    rw [helstromTest_traceDistance]
    norm_num
  rw [hval] at h
  exact h

/-- Non-vacuity of `helstrom_upper` for an arbitrary qubit effect and arbitrary states. -/
example (ρ0 ρ1 : State (Fin 2)) (M0 : CMatrix (Fin 2)) (hM0 : M0.PosSemidef)
    (hM0I : (1 - M0).PosSemidef) :
    helstromScore (1 / 4) (3 / 4) ρ0 ρ1 M0 ≤
      1 / 2 * (1 + traceNorm (helstromDelta (1 / 4) (3 / 4) ρ0 ρ1)) :=
  helstrom_upper _ _ _ _ (by norm_num) M0 hM0 hM0I

end

end Coelestis.QuantumInformation
