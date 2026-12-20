import Coelestis.ParticlePhysics.SU5WeinbergAngle
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Tests for `sin²θ_W = 3/8` in SU(5)

Fixture: the Standard Model charges on the `5 = (d, d, d, e⁺, ν̄)`,
`q = (−1/3, −1/3, −1/3, 1, 0)`. Known answers: `Tr_{5̄}(T₃²) = 1/2`, `Tr_{5̄}(Q²) = 4/3`,
`Tr_{gen}(Q²) = 16/3`, `Tr_{5̄}(Y²) = 5/6`; the couplings `g = g₁ = 1`, `c = g' = √(3/5)`
satisfy the coupling hypotheses.
-/

namespace Coelestis.ParticlePhysics.Test

open Coelestis.ParticlePhysics

private noncomputable def qSM : Fin 5 → ℝ := ![-1 / 3, -1 / 3, -1 / 3, 1, 0]

/-- Known answer: `Tr_{5̄}(T₃²) = 1/2` and `Tr_{5̄}(Q²) = 4/3`. -/
example : su5TraceSqFiveBar su5IsospinT3 = 1 / 2 ∧ su5TraceSqFiveBar qSM = 4 / 3 := by
  simp only [su5TraceSqFiveBar, Fin.sum_univ_five, su5IsospinT3, qSM, Matrix.cons_val,
    Fin.isValue]
  norm_num

/-- Known answer: `Tr(Q²) = 16/3` over one generation `5̄ ⊕ 10`. -/
example : su5TraceSqGeneration qSM = 16 / 3 := by
  simp only [su5TraceSqGeneration, su5TraceSqFiveBar, su5TraceSqTen, Fin.sum_univ_five, qSM,
    Matrix.cons_val, Fin.isValue, Fin.reduceLT, ite_true, ite_false]
  norm_num

private lemma qSM_hyps : (qSM 0 = qSM 1 ∧ qSM 1 = qSM 2) ∧ ∑ i, qSM i = 0 ∧ qSM 4 = 0 ∧
    qSM 3 - su5IsospinT3 3 = qSM 4 - su5IsospinT3 4 := by
  simp only [Fin.sum_univ_five, qSM, su5IsospinT3, Matrix.cons_val, Fin.isValue]
  norm_num

/-- Non-vacuity of the trace version: the Standard Model charges satisfy all hypotheses. -/
example : su5TraceSqFiveBar su5IsospinT3 / su5TraceSqFiveBar qSM = 3 / 8 :=
  (su5_trace_ratio_three_eighths qSM_hyps.1 qSM_hyps.2.1 qSM_hyps.2.2.1 qSM_hyps.2.2.2).1

/-- Non-vacuity of the coupling version with `g = g₁ = 1` and `c = g' = √(3/5)`. -/
example : weinbergSinSq 1 (Real.sqrt (3 / 5)) = 3 / 8 := by
  have hc : Real.sqrt (3 / 5) ^ 2 = 3 / 5 := Real.sq_sqrt (by norm_num)
  have hNorm : Real.sqrt (3 / 5) ^ 2 * su5TraceSqFiveBar (qSM - su5IsospinT3)
      = su5TraceSqFiveBar su5IsospinT3 := by
    rw [hc]
    simp only [su5TraceSqFiveBar, Fin.sum_univ_five, qSM, su5IsospinT3, Pi.sub_apply,
      Matrix.cons_val, Fin.isValue]
    norm_num
  exact (su5_weinberg_angle (g₁ := 1) qSM_hyps.1 qSM_hyps.2.1 qSM_hyps.2.2.1 qSM_hyps.2.2.2
    hNorm (by ring) rfl one_ne_zero).2

end Coelestis.ParticlePhysics.Test
