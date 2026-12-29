import Coelestis.Response.RamseyShieldingGroundHessian

/-! # RS-13 · Ground Hessian with an imaginary virtual transition

For the actual two-level ground energy, the direct term is three and the
nonzero virtual term is one. The mixed Hessian is four. -/

set_option autoImplicit false

open Matrix Coelestis.Response
open scoped ContDiff

namespace CoelestisTest.Response

private def e (i : Fin 2) : ℝ := if i = 0 then 0 else 2

private def A : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; -Complex.I, 0]

private def B : Matrix (Fin 2) (Fin 2) ℂ := -A

private def C : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i => if i = 0 then 3 else 0

private theorem simpleGround : IsSimpleGround e 0 := by
  intro i hi
  fin_cases i <;> simp_all [e]

private theorem hermitianA : A.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, Matrix.conjTranspose_apply, Complex.star_def]

private theorem hermitianB : B.IsHermitian := hermitianA.neg

private theorem hermitianC : C.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [C, Matrix.conjTranspose_apply, Complex.star_def]

private theorem numericalRamsey : ramseyShielding e A B C 0 = 4 := by
  have hErase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  rw [ramseyShielding, hErase, Finset.sum_singleton]
  norm_num [e, A, B, C, Complex.mul_re, Complex.mul_im]

example :
    let W := fun p : ℝ × ℝ => ramseyGroundEnergy e A B C p.1 p.2
    ContDiffAt ℝ 2 W 0 ∧ iteratedFDeriv ℝ 2 W 0 ![(1, 0), (0, 1)] = 4 := by
  refine ⟨ramseyGroundEnergy_contDiffAt e A B C 0 simpleGround hermitianA hermitianB hermitianC, ?_⟩
  simpa only [numericalRamsey] using
    ramseyGroundEnergy_mixedHessian e A B C 0 simpleGround hermitianA hermitianB hermitianC

end CoelestisTest.Response
