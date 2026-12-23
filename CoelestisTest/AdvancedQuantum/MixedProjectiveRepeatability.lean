import Coelestis.AdvancedQuantum.MixedProjectiveRepeatability

open Coelestis.AdvancedQuantum

open Matrix

example : trace ((1 : Matrix Unit Unit ℂ) *
    projectiveDensityPosterior 1 (1 : Matrix Unit Unit ℂ)) = 1 :=
  (mixed_projective_repeatability 1 1 (by simp) (by simp [Matrix.trace])).1

/-! QA-34: a qubit with the projector `|0⟩⟨0|` and a mixed state with off-diagonal coherence
`ρ = [[1/2, 1/4], [1/4, 1/2]]`. The outcome probability is `1/2` and the posterior is `|0⟩⟨0|`. -/

private def qubitP : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
private noncomputable def qubitRho : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, 1 / 4; 1 / 4, 1 / 2]

private lemma qubitP_idem : qubitP * qubitP = qubitP := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qubitP, Matrix.mul_apply, Fin.sum_univ_two]

private lemma qubit_prob : trace (qubitP * qubitRho) = 1 / 2 := by
  simp [qubitP, qubitRho, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

-- Known answer: the coherence is removed and the posterior is the projector itself.
example : projectiveDensityPosterior qubitP qubitRho = qubitP := by
  rw [projectiveDensityPosterior, qubit_prob]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitP, qubitRho, Matrix.mul_apply, Fin.sum_univ_two]

-- Non-vacuity with a nontrivial projector and a mixed state.
example : trace (qubitP * projectiveDensityPosterior qubitP qubitRho) = 1 ∧
    projectiveDensityPosterior qubitP (projectiveDensityPosterior qubitP qubitRho) =
      projectiveDensityPosterior qubitP qubitRho :=
  mixed_projective_repeatability qubitP qubitRho qubitP_idem (by rw [qubit_prob]; norm_num)
