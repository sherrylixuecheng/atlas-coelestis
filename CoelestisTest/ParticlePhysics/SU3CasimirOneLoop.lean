import Coelestis.ParticlePhysics.SU3CasimirOneLoop

/-!
# Tests for PP-13: SU(3) Casimirs and the one-loop beta function

Known answers for the structure constants (`f_123 = 1`, `f_147 = 1/2`), the generator
normalization, and the one-loop coefficient; non-vacuity witnesses for the asymptotic-freedom
theorem (QCD with six flavours) and its converse direction (seventeen flavours).
-/

set_option autoImplicit false

namespace CoelestisTest.ParticlePhysics.SU3CasimirOneLoop

open Matrix Coelestis.ParticlePhysics

/-- Known answer: `f_123 = 1` (indices `0, 1, 2`), computed from the trace formula. -/
example : su3StructureConst 0 1 2 = 1 := by
  simp [su3StructureConst, su3Gen, gellMann_eq, Matrix.trace, Fin.sum_univ_three]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Known answer: `f_147 = 1/2` (indices `0, 3, 6`). -/
example : su3StructureConst 0 3 6 = 1 / 2 := by
  simp [su3StructureConst, su3Gen, gellMann_eq, Matrix.trace, Fin.sum_univ_three]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Known answer: `tr(T_8 T_8) = 1/2` from the normalization theorem. -/
example : trace (su3Gen 7 * su3Gen 7) = 1 / 2 := by
  rw [trace_su3Gen_mul]; simp

/-- Known answer: the model formula gives `b₀ = 7` for `C_A = 3`, `T_F = 1/2`, `n_f = 6`. -/
example : oneLoopCoeff 3 (1 / 2) 6 = 7 := by
  norm_num [oneLoopCoeff]

/-- Non-vacuity witness: QCD with six flavours at `g = 1` is asymptotically free. -/
example : oneLoopBeta su3AdjointCasimir su3FundamentalIndex 6 1 < 0 :=
  (su3_asymptotic_freedom 6 1 one_pos).mpr (by norm_num)

/-- The converse direction is not vacuous: with seventeen flavours the beta function is not
  negative. -/
example : ¬ oneLoopBeta su3AdjointCasimir su3FundamentalIndex 17 1 < 0 := by
  rw [su3_asymptotic_freedom 17 1 one_pos]; norm_num

end CoelestisTest.ParticlePhysics.SU3CasimirOneLoop
