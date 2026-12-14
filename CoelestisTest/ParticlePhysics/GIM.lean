import Coelestis.ParticlePhysics.GIM

/-!
# Tests for PP-11 · GIM mechanism

1. **The hypotheses can hold together**: the identity, the swap matrix and every Cabibbo rotation
   lie in `Matrix.unitaryGroup`, so `ncCoeff_eq_one` applies to them.
2. **Known answer**: for the Cabibbo row at `θ = π / 4` the `d̄ s` coefficient is `1 / 2`, and the
   pre-GIM criterion reports a flavour-changing term.
3. **Known answer**: at `θ = 0` the single row has no `d̄ s` term, and for the full Cabibbo matrix at
   `θ = π / 4` the neutral current on `d = (1, 2)` equals `|1|² + |2|² = 5`.
4. **Known answer (non-unitary contrast)**: for the non-unitary `V = [[1, 1], [0, 1]]` the
   coefficient matrix has the off-diagonal entry `1`, so unitarity cannot be dropped.
-/

namespace Coelestis.ParticlePhysics.Test

open Matrix

/-- Test 1: the hypotheses are satisfiable, for the identity and for every Cabibbo angle. -/
example : (1 : Matrix (Fin 3) (Fin 3) ℂ) ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
  Submonoid.one_mem _

example (θ : ℝ) : cabibboMatrix θ ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  cabibboMatrix_mem_unitaryGroup θ

/-- Test 2: at `θ = π / 4` the pre-GIM `d̄ s` coefficient is `1 / 2`. -/
example : ncCoeff (cabibboRow (Real.pi / 4)) 0 1 = 1 / 2 := by
  have hhalf : Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) = 1 / 2 := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four, ← sq, div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [ncCoeff_cabibboRow_offDiag, hhalf]
  norm_num

example : ncCoeff (cabibboRow (Real.pi / 4)) 0 1 ≠ 0 := by
  rw [ncCoeff_cabibboRow_offDiag_ne_zero_iff]
  intro k hk
  have hk' : (k : ℝ) = 1 / 2 := by
    have hpi := Real.pi_pos
    field_simp at hk
    nlinarith
  have hlo : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < k by rw [hk']; norm_num)
  have hhi : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by rw [hk']; norm_num)
  omega

/-- Test 3: at `θ = 0` there is no flavour-changing term. -/
example : ncCoeff (cabibboRow 0) 0 1 = 0 := by
  rw [ncCoeff_cabibboRow_offDiag]; simp

/-- Test 3: the GIM current is flavour-diagonal: on `d = (1, 2)` it is `5`. -/
example : neutralCurrent (cabibboMatrix (Real.pi / 4)) ![1, 2] = 5 := by
  rw [neutralCurrent_eq_diag _ (cabibboMatrix_mem_unitaryGroup _)]
  simp [Fin.sum_univ_two, map_ofNat]
  norm_num

/-- Test 4: a non-unitary mixing does produce a flavour-changing coefficient. -/
example : ncCoeff !![(1 : ℂ), 1; 0, 1] 0 1 = 1 := by
  simp [ncCoeff, Matrix.mul_apply, Fin.sum_univ_two]

end Coelestis.ParticlePhysics.Test
