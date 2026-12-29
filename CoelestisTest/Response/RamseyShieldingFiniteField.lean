import Coelestis.Response.RamseyShieldingFiniteField

/-! # RS-13 · Complex two-level finite-field shielding

The signed field couplings have an imaginary off-diagonal matrix element.
The direct ground-state entry is three and the virtual correction is one.
The actual four-energy quotient converges to four. -/

set_option autoImplicit false

open Matrix Filter Coelestis.Response
open scoped Topology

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
    let E := ramseyGroundEnergy e A B C
    Tendsto (fun t : ℝ => (E t t - E t (-t) - E (-t) t + E (-t) (-t)) / (4 * t ^ 2))
      (𝓝[≠] 0) (𝓝 4) := by
  simpa only [numericalRamsey] using
    tendsto_ramsey_finiteField e A B C 0 simpleGround hermitianA hermitianB hermitianC

end CoelestisTest.Response
