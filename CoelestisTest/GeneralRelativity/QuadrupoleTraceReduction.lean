import Coelestis.GeneralRelativity.QuadrupoleTraceReduction

/-!
# Tests for GR-09 · Trace reduction of the quadrupole formula

Known answers: a pure-trace tensor has zero TT part along the third axis; the moment
`diag(1, 0, 0)` (a rod along the first axis, not trace-free) has `tr(Q²) = 2/3`, and its TT part
along the third axis equals that of its trace-free part. The isotropic-law witness for the
hypotheses of GR-09.7 is the projected Gaussian of the host test file.
-/

namespace Coelestis.GeneralRelativity.TraceReductionTest

open Matrix

private noncomputable def zAxis : QuadrupoleDirection :=
  ⟨![0, 0, 1], by simp [Fin.sum_univ_three]⟩

private noncomputable def rod : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 0; 0, 0, 0]

/-- A pure-trace tensor radiates nothing: its TT part vanishes. -/
example : quadrupoleTT zAxis (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  have h := quadrupoleTT_add_smul_one zAxis 0 1
  rw [zero_add, one_smul] at h
  rw [h]
  ext i j
  simp [quadrupoleTT, quadrupoleTransverse]

/-- Direct check of the TT part of the rod along `z`: `diag(1/2, −1/2, 0)`. -/
example : quadrupoleTT zAxis rod = !![1/2, 0, 0; 0, -1/2, 0; 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quadrupoleTT, quadrupoleTransverse, zAxis, rod, trace, Fin.sum_univ_three,
      Matrix.mul_apply] <;> norm_num

/-- `tr(Q²) = tr(I²) − (tr I)²/3 = 1 − 1/3 = 2/3` for the rod. -/
example : trace ((rod - (trace rod / 3) • 1) * (rod - (trace rod / 3) • 1)) = 2 / 3 := by
  rw [quadrupoleTraceFree_sq_trace]
  simp [rod, trace, Fin.sum_univ_three]
  norm_num

end Coelestis.GeneralRelativity.TraceReductionTest
