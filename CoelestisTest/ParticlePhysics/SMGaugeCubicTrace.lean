import Coelestis.ParticlePhysics.SMGaugeCubicTrace

/-! PP-12 draft tests. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false
open Matrix
namespace Coelestis.ParticlePhysics.Test

-- Known answer: the observed hypercharges cancel the cubic trace for all traceless A and B.
example (A : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : trace A = 0) (hB : trace B = 0) :
    smGaugeCubicTrace A B (1 / 6) (-2 / 3) (1 / 3) (-1 / 2) 1 = 0 :=
  (sm_gauge_cubic_trace_eq_zero_iff (1 / 6) (-2 / 3) (1 / 3) (-1 / 2) 1).mpr
    (by norm_num) A B hA hB

-- Wrong lepton charge: the cancellation fails for some A and B.
example : ¬ ∀ (A : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ),
    trace A = 0 → trace B = 0 →
      smGaugeCubicTrace A B (1 / 6) (-2 / 3) (1 / 3) (1 / 2) 1 = 0 := by
  rw [sm_gauge_cubic_trace_eq_zero_iff]
  norm_num

end Coelestis.ParticlePhysics.Test
