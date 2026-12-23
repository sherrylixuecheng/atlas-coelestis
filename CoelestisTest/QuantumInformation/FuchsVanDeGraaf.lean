import Coelestis.QuantumInformation.FuchsVanDeGraaf

/-!
# QI-30 · Fuchs–van de Graaf inequalities (tests)

Non-vacuity and known answers: identical states (`F = 1`, `D = 0`), orthogonal pure
qubit states (`F = 0`, `D = 1`), commuting diagonal states `diag(1, 0)`, `diag(1/2, 1/2)`
with `F = √(1/2)`, and `diag(1, 0)`, `diag(0, 1)` with `D = 1`.
-/

namespace Coelestis.QuantumInformation

open QIT Matrix
open scoped ComplexOrder MatrixOrder

noncomputable section

/-- Computational basis ket `|0⟩`. -/
private def fvdgTestKet0 : PureVector (Fin 2) where
  amp := ![1, 0]
  trace_rankOne_eq_one := by simp [dotProduct, Fin.sum_univ_two]

/-- Computational basis ket `|1⟩`. -/
private def fvdgTestKet1 : PureVector (Fin 2) where
  amp := ![0, 1]
  trace_rankOne_eq_one := by simp [dotProduct, Fin.sum_univ_two]

/-- A diagonal qubit density matrix `diag(p₀, p₁)`. -/
private def fvdgTestDiag (p : Fin 2 → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : p 0 + p 1 = 1) : State (Fin 2) where
  matrix := diagonal (fun i => (p i : ℂ))
  pos := Matrix.PosSemidef.diagonal (by
    intro i
    exact Complex.zero_le_real.mpr (hp i))
  trace_eq_one := by
    rw [Matrix.trace_diagonal, Fin.sum_univ_two]
    exact_mod_cast hp1

private theorem fvdgTest_overlap01 : fvdgOverlap fvdgTestKet0 fvdgTestKet1 = 0 := by
  simp [fvdgOverlap, fvdgTestKet0, fvdgTestKet1, Fin.sum_univ_two]

private theorem fvdgTest_overlap00 : fvdgOverlap fvdgTestKet0 fvdgTestKet0 = 1 := by
  simp [fvdgOverlap, fvdgTestKet0, Fin.sum_univ_two]

/-! ### Identical states: `F = 1`, `D = 0` -/

example {a : Type*} [Fintype a] [DecidableEq a] (ρ : State a) : fvdgTraceDistance ρ ρ = 0 := by
  simp [fvdgTraceDistance]

example {a : Type*} [Fintype a] [DecidableEq a] (ρ : State a) : fvdgFidelity ρ ρ = 1 := by
  have hA := psdSqrt_mul_self_of_posSemidef ρ.pos
  have hsq : psdSqrt ρ.matrix * ρ.matrix * psdSqrt ρ.matrix = ρ.matrix * ρ.matrix := by
    calc psdSqrt ρ.matrix * ρ.matrix * psdSqrt ρ.matrix
        = psdSqrt ρ.matrix * (psdSqrt ρ.matrix * psdSqrt ρ.matrix) * psdSqrt ρ.matrix := by
          rw [hA]
      _ = (psdSqrt ρ.matrix * psdSqrt ρ.matrix) * (psdSqrt ρ.matrix * psdSqrt ρ.matrix) := by
          simp only [Matrix.mul_assoc]
      _ = ρ.matrix * ρ.matrix := by rw [hA]
  have hroot : psdSqrt (ρ.matrix * ρ.matrix) = ρ.matrix :=
    CFC.sqrt_mul_self ρ.matrix ρ.pos.nonneg
  show (psdSqrt (psdSqrt ρ.matrix * ρ.matrix * psdSqrt ρ.matrix)).trace.re = 1
  rw [hsq, hroot]
  exact ρ.trace_re_eq_one

/-! ### Orthogonal pure states: `F = 0`, `D = 1` -/

example : fvdgFidelity fvdgTestKet0.state fvdgTestKet1.state = 0 := by
  rw [fvdg_pure_fidelity, fvdgTest_overlap01, norm_zero]

example : fvdgTraceDistance fvdgTestKet0.state fvdgTestKet1.state = 1 := by
  rw [fvdg_pure_traceDistance, fvdgTest_overlap01]
  simp

/-- Same pure state: `F = 1`, `D = 0`. -/
example : fvdgTraceDistance fvdgTestKet0.state fvdgTestKet0.state = 0 := by
  rw [fvdg_pure_traceDistance, fvdgTest_overlap00]
  simp

/-- Non-vacuity of the pure-state statement: the hypotheses hold together. -/
example : ∃ ψ φ : PureVector (Fin 2),
    1 - fvdgFidelity ψ.state φ.state ≤ fvdgTraceDistance ψ.state φ.state ∧
      fvdgTraceDistance ψ.state φ.state = √(1 - fvdgFidelity ψ.state φ.state ^ 2) :=
  ⟨fvdgTestKet0, fvdgTestKet1, fvdg_pure _ _⟩

/-! ### Commuting diagonal states: `ρ = diag(1, 0)`, `σ = diag(1/2, 1/2)` -/

/-- `diag(1, 0)`. -/
private def fvdgTestRho : State (Fin 2) :=
  fvdgTestDiag ![1, 0] (by intro i; fin_cases i <;> norm_num) (by norm_num)

/-- `diag(1/2, 1/2)`. -/
private def fvdgTestSigma : State (Fin 2) :=
  fvdgTestDiag ![1 / 2, 1 / 2] (by intro i; fin_cases i <;> norm_num) (by norm_num)

private theorem fvdgTest_rho_eq :
    fvdgTestRho.matrix = (1 : CMatrix (Fin 2)) *
      diagonal (fun i => ((![1, 0] : Fin 2 → ℝ) i : ℂ)) * (1 : CMatrix (Fin 2))ᴴ := by
  simp [fvdgTestRho, fvdgTestDiag]

private theorem fvdgTest_sigma_eq :
    fvdgTestSigma.matrix = (1 : CMatrix (Fin 2)) *
      diagonal (fun i => ((![1 / 2, 1 / 2] : Fin 2 → ℝ) i : ℂ)) * (1 : CMatrix (Fin 2))ᴴ := by
  simp [fvdgTestSigma, fvdgTestDiag]

private theorem fvdgTest_one_unitary : (1 : CMatrix (Fin 2))ᴴ * 1 = 1 := by simp

example : fvdgFidelity fvdgTestRho fvdgTestSigma = √(1 / 2) := by
  rw [fvdg_commuting_fidelity _ _ _ fvdgTest_one_unitary _ _ fvdgTest_rho_eq fvdgTest_sigma_eq]
  simp [Fin.sum_univ_two]

/-- `diag(0, 1)`, orthogonal to `diag(1, 0)`. -/
private def fvdgTestTau : State (Fin 2) :=
  fvdgTestDiag ![0, 1] (by intro i; fin_cases i <;> norm_num) (by norm_num)

private theorem fvdgTest_tau_eq :
    fvdgTestTau.matrix = (1 : CMatrix (Fin 2)) *
      diagonal (fun i => ((![0, 1] : Fin 2 → ℝ) i : ℂ)) * (1 : CMatrix (Fin 2))ᴴ := by
  simp [fvdgTestTau, fvdgTestDiag]

example : fvdgTraceDistance fvdgTestRho fvdgTestTau = 1 := by
  rw [fvdg_commuting_traceDistance _ _ _ fvdgTest_one_unitary _ _ fvdgTest_rho_eq
    fvdgTest_tau_eq]
  norm_num [Fin.sum_univ_two]

/-- Non-vacuity of the commuting upper bound on a non-trivial pair. -/
example : fvdgTraceDistance fvdgTestRho fvdgTestSigma ≤
    √(1 - fvdgFidelity fvdgTestRho fvdgTestSigma ^ 2) :=
  fvdg_commuting_upper _ _ _ fvdgTest_one_unitary _ _ fvdgTest_rho_eq fvdgTest_sigma_eq

-- No spectral or commutativity witness is required, even with a singular first state.
example (σ : State (Fin 2)) : fvdgTraceDistance fvdgTestRho σ ≤
    √(1 - fvdgFidelity fvdgTestRho σ ^ 2) :=
  fvdg_upper _ _

end

end Coelestis.QuantumInformation
