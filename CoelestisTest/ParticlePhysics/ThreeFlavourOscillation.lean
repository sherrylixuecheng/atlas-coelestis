import Coelestis.ParticlePhysics.ThreeFlavourOscillation

/-!
# Tests for the three-flavour (PMNS) oscillation module (PP-05 extension)

Non-vacuity: the identity mixing matrix is unitary, so the hypotheses of `pmnsProb_eq` and
`pmnsProb_sum_eq_one` hold together; the reciprocity theorems hold for the real identity.
Known answers: without mixing there is no transition `e → μ`, and the diagonal quartet of the
identity matrix is `1`.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics.ThreeFlavourOscillationTest

open Matrix Complex ComplexConjugate Coelestis.ParticlePhysics

/-- The identity mixing matrix is unitary. -/
private theorem one_mem_unitary : (1 : Matrix (Fin 3) (Fin 3) ℂ) ∈ unitaryGroup (Fin 3) ℂ :=
  Submonoid.one_mem _

/-- Non-vacuity of the headline: the formula applies to the identity mixing matrix. -/
example (E : Fin 3 → ℝ) (t : ℝ) (α β : Fin 3) :
    pmnsProb 1 E t α β =
      (if α = β then 1 else 0)
        - 4 * ∑ i, ∑ j, (if i < j then
            (pmnsQuartet 1 α β i j).re * Real.sin ((E i - E j) * t / 2) ^ 2 else 0)
        + 2 * ∑ i, ∑ j, (if i < j then
            (pmnsQuartet 1 α β i j).im * Real.sin ((E i - E j) * t) else 0) :=
  pmnsProb_eq 1 one_mem_unitary E t α β

/-- Probability conservation for the identity mixing matrix. -/
example (E : Fin 3 → ℝ) (t : ℝ) : ∑ β, pmnsProb 1 E t 0 β = 1 :=
  pmnsProb_sum_eq_one 1 one_mem_unitary E t 0

/-- Reciprocity applies to a rephased real matrix (all phases zero, `O = 1`). -/
example (E : Fin 3 → ℝ) (t : ℝ) :
    pmnsProb (rephase 0 0 ((1 : Matrix (Fin 3) (Fin 3) ℝ).map ((↑) : ℝ → ℂ))) E t 0 2 =
      pmnsProb (rephase 0 0 ((1 : Matrix (Fin 3) (Fin 3) ℝ).map ((↑) : ℝ → ℂ))) E t 2 0 :=
  pmnsProb_symm_of_rephase 0 0 1 E t 0 2

/-- Known answer: without mixing there is no `e → μ` transition. -/
example (E : Fin 3 → ℝ) (t : ℝ) : pmnsProb 1 E t 0 1 = 0 := by
  simp [pmnsProb, pmnsAmplitude, Fin.sum_univ_three, Matrix.one_apply]

/-- Known answer: the diagonal quartet of the identity is `1`. -/
example : pmnsQuartet (1 : Matrix (Fin 3) (Fin 3) ℂ) 0 0 0 0 = 1 := by
  simp [pmnsQuartet]

end Coelestis.ParticlePhysics.ThreeFlavourOscillationTest
