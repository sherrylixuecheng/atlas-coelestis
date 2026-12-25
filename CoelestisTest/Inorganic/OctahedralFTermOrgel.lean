import Coelestis.Inorganic.OctahedralFTermOrgel

/-!
# Tests for the octahedral F-term Orgel diagram (IC-06)

Non-vacuity: the octahedral operator `6 • P_eg − 4 • P_t2g` (Dq = 1) satisfies all hypotheses,
and the d², d⁸, d³ and d⁷ theorems apply to it. Known answers: the pair and triple operators of
the identity are 2 and 3 (electron number), the free-ion limit Dq = 0 of the ³T₁g secular
equation has roots `E_F` and `E_F + 15 B`, the filled shell feels the trace, and the high-spin d⁴/d⁵/d⁶ levels at Dq = 1.
-/

set_option autoImplicit false

namespace CoelestisTest.Inorganic.OctahedralFTermOrgel

open Matrix Coelestis.Inorganic

/-- The octahedral one-electron operator at Dq = 1. -/
noncomputable def hOct : Matrix (Fin 5) (Fin 5) ℝ := (6 : ℝ) • projEg + (-4 : ℝ) • projT2g

theorem hOct_c4 : hOct * c4Matrix = c4Matrix * hOct := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hOct, c4Matrix, projEg, projT2g, Matrix.mul_apply, Fin.sum_univ_five]

theorem hOct_c3 : hOct * c3Matrix = c3Matrix * hOct := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hOct, c3Matrix, projEg, projT2g, Matrix.mul_apply, Fin.sum_univ_five] <;> ring

theorem hOct_trace : hOct.trace = 0 := by
  simp [hOct, Matrix.trace, Fin.sum_univ_five, projEg, projT2g]
  norm_num

theorem hOct_gap : hOct 3 3 - hOct 0 0 = 10 * 1 := by
  simp [hOct, projEg, projT2g]
  norm_num

/-- All hypotheses hold together: the d² weak-field form at Dq = 1. -/
example (EF B : ℝ) :
    weakFieldBasisInv * d2Hamiltonian hOct EF B * weakFieldBasis = tsBlock EF B 1 :=
  (d2_weak_field hOct 1 EF B hOct_c4 hOct_c3 hOct_trace hOct_gap).2

/-- d⁸ at Dq = 1 has the d² form at Dq = −1. -/
example (EF B : ℝ) :
    weakFieldBasisInv * d8Hamiltonian hOct EF B * weakFieldBasis = tsBlock EF B (-1) :=
  (d8_weak_field hOct 1 EF B hOct_c4 hOct_c3 hOct_trace hOct_gap).2

/-- d³ and d⁷ at Dq = 1. -/
example (EF B : ℝ) :
    quartetBasisInv * d3Hamiltonian hOct EF B * quartetBasis = tsBlock EF B (-1) ∧
      quartetBasisInv * d7Hamiltonian hOct EF B * quartetBasis = tsBlock EF B 1 :=
  ⟨(d3_weak_field hOct 1 EF B hOct_c4 hOct_c3 hOct_trace hOct_gap).2,
    (d7_weak_field hOct 1 EF B hOct_c4 hOct_c3 hOct_trace hOct_gap).2⟩

/-- Known answer: two electrons, so the identity acts as 2 on pairs. -/
example : pairOp 1 = (2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ) := by
  ext p q
  fin_cases p <;> fin_cases q <;> simp [pairOp, pairFst, pairSnd, Matrix.one_apply] <;> norm_num

set_option maxHeartbeats 2000000 in
/-- Known answer: three electrons, so the identity acts as 3 on triples. -/
example : tripleOp 1 = (3 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ) := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [tripleOp, tripleIdx, Matrix.det_fin_three, Matrix.one_apply]

/-- Known answer: at zero field the ³T₁g secular roots are the free-ion `E_F` and `E_F + 15 B`. -/
example (EF B : ℝ) :
    ((tsBlock EF B 0).submatrix ![4, 5] ![4, 5] - EF • 1).det = 0 ∧
      ((tsBlock EF B 0).submatrix ![4, 5] ![4, 5] - (EF + 15 * B) • 1).det = 0 := by
  rw [t1_secular, t1_secular]
  constructor <;> ring

/-- Known answer: the ³F/³P projectors have traces 7 and 3. -/
example : projF.trace + projP.trace = 10 := by
  rw [projF_projP_spectral.1, projF_projP_spectral.2.1]
  norm_num

/-- Non-crossing at B = 1 for the sample field Dq = −2. -/
example : d2TanabeSuganoLower 1 (-2) < d2TanabeSuganoUpper 1 (-2) :=
  t1_noncrossing 1 (-2) one_pos

/-- High-spin witnesses at Dq = 1: d⁶ ground ⁵T₂g at `E_D − 4`, d⁴ ground ⁵E_g at `E_D − 6`,
d⁵ unsplit. -/
example (ED ES : ℝ) :
    d6Hamiltonian hOct ED 0 0 = ED - 4 ∧ d4Hamiltonian hOct ED 3 3 = ED - 6 ∧
      d5Energy hOct ES = ES := by
  refine ⟨?_, ?_, d5_sextet_unsplit hOct ES hOct_trace⟩
  · rw [d6_quintet hOct 1 ED hOct_c4 hOct_c3 hOct_trace hOct_gap]
    simp [projEg, projT2g]
  · rw [d4_quintet hOct 1 ED hOct_c4 hOct_c3 hOct_trace hOct_gap]
    simp [projEg, projT2g]

/-- Known answer: the filled-shell field of the identity is 5 (five electrons). -/
example : fiveOp 1 = 5 := by
  rw [fiveOp_eq_trace]
  simp [Matrix.trace]

set_option maxHeartbeats 2000000 in
/-- Known answer: four electrons, so the identity acts as 4 on quadruples. -/
example : quadOp 1 = (4 : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ) := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [quadOp, quadIdx, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove,
      Matrix.one_apply]

end CoelestisTest.Inorganic.OctahedralFTermOrgel
