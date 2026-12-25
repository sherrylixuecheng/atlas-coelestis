import Coelestis.Inorganic.OctahedralDSplitting

/-!
# Tests for the octahedral D-term splitting (IC-06)

Non-vacuity: the operator `6 • P_eg − 4 • P_t2g` (Dq = 1) commutes with both generators, has
zero trace and gap 10, so all hypotheses of `octahedral_d_levels` hold together.
Known answers: orbital values at special points, `C₄⁴ = 1`, `C₃³ = 1`, and a
non-commuting operator (coupling xy and yz) that the symmetry rules out.
-/

set_option autoImplicit false

namespace CoelestisTest.Inorganic.OctahedralDSplitting

open Matrix Coelestis.Inorganic

/-- The octahedral D-term operator at Dq = 1. -/
noncomputable def hWitness : Matrix (Fin 5) (Fin 5) ℝ := (6 : ℝ) • projEg + (-4 : ℝ) • projT2g

theorem witness_c4 : hWitness * c4Matrix = c4Matrix * hWitness := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hWitness, c4Matrix, projEg, projT2g, Matrix.mul_apply, Fin.sum_univ_five]

theorem witness_c3 : hWitness * c3Matrix = c3Matrix * hWitness := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hWitness, c3Matrix, projEg, projT2g, Matrix.mul_apply, Fin.sum_univ_five] <;> ring

theorem witness_trace : hWitness.trace = 0 := by
  simp [hWitness, Matrix.trace, Fin.sum_univ_five, projEg, projT2g]
  norm_num

theorem witness_gap : hWitness 3 3 - hWitness 0 0 = 10 * 1 := by
  simp [hWitness, projEg, projT2g]
  norm_num

/-- All hypotheses hold together; the theorem then returns the e_g level 6 on `x² − y²`. -/
example : hWitness *ᵥ (Pi.single 3 1) = (6 * 1 : ℝ) • Pi.single 3 1 :=
  eg_eigen hWitness 1 witness_c4 witness_c3 witness_trace witness_gap _
    (by simp) (by simp) (by simp)

/-- One hole (d⁹): with Dq = 1 the e_g hole lies below the t₂g hole. -/
example : (-hWitness) 3 3 < (-hWitness) 0 0 :=
  (d9_hole_levels hWitness 1 witness_c4 witness_c3 witness_trace witness_gap one_pos).2.1

/-- Known answer: `x² − y²` orbital at (1, 0, 0) is 1/2, `xy` at (1, 1, 0) is 1. -/
example : dOrbital 3 1 0 0 = 1 / 2 ∧ dOrbital 0 1 1 0 = 1 := by
  simp [dOrbital]

/-- Known answer: the C₄ matrix has order dividing 4. -/
example : c4Matrix * c4Matrix * c4Matrix * c4Matrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [c4Matrix, Matrix.mul_apply, Fin.sum_univ_five]

/-- Known answer: the C₃ matrix has order dividing 3. -/
example : c3Matrix * c3Matrix * c3Matrix = 1 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcube : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hsq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [c3Matrix, Matrix.mul_apply, Fin.sum_univ_five]
  all_goals ring_nf
  all_goals simp only [hsq, hcube]
  all_goals ring_nf

/-- A coupling between xy and yz does not commute with C₃, so the symmetry hypothesis is
not vacuous. -/
example : (Matrix.single (0 : Fin 5) (1 : Fin 5) (1 : ℝ)) * c3Matrix ≠
    c3Matrix * Matrix.single (0 : Fin 5) (1 : Fin 5) (1 : ℝ) := by
  intro hEq
  have hEntry := congrFun (congrFun hEq 0) 0
  simp [c3Matrix, Matrix.mul_apply, Matrix.single_apply] at hEntry

end CoelestisTest.Inorganic.OctahedralDSplitting
