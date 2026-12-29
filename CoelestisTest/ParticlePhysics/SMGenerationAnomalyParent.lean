import Coelestis.ParticlePhysics.SMGenerationAnomalyParent

/-! PP-12 verification of the generator hypotheses and a hypercharge matrix entry. -/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics.Test

open Matrix

-- A genuine traceless nonzero generator in each simple factor, with nonzero abelian parameter.
example : ∃ (A : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ),
    trace A = 0 ∧ trace B = 0 ∧ A ≠ 0 ∧ B ≠ 0 ∧ t ≠ 0 ∧
      trace (smGenerationGaugeAction A B t ^ 3) = 0 := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![1, -1, 0]
  let B : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, -1]
  have hA : trace A = 0 := by norm_num [A, trace_fin_three, Fin.sum_univ_three]
  have hB : trace B = 0 := by norm_num [B, trace_fin_two]
  refine ⟨A, B, 5, hA, hB, ?_, ?_, by norm_num,
    (sm_generation_anomaly_cancellation A B hA hB 5).1⟩
  · intro h
    have hh := congrFun (congrFun h 0) 0
    norm_num [A] at hh
  · intro h
    have hh := congrFun (congrFun h 0) 0
    norm_num [B] at hh

-- The singlet eᶜ carries +1 in the left-handed convention.
example :
    let e : SMGenerationGaugeBasis := .inr (.inr (.inr (.inr ())))
    smGenerationGaugeAction 0 0 5 e e = 5 := by
  simp [smGenerationGaugeAction, fromBlocks, sm_generation_hypercharge_values.2.2.2.2]

end Coelestis.ParticlePhysics.Test
