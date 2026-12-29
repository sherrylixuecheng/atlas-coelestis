import Coelestis.Response.RPAPrimaryModes

/-! # RS-09 · Complex generalized mode in a singular one-sector system

The pure imaginary vector (i,−i) maps to the nonzero ordinary zero mode
(i,i). The zero primary space is the square kernel, which strictly contains
the ordinary eigenspace. -/

set_option autoImplicit false

open Matrix Module.End Coelestis.Response
open scoped MatrixOrder

namespace CoelestisTest.Response

private noncomputable def A : Matrix Unit Unit ℝ := diagonal fun _ => 1 / 2

private noncomputable def B : Matrix Unit Unit ℝ := diagonal fun _ => -(1 / 2)

private noncomputable def f : Module.End ℂ (Unit ⊕ Unit → ℂ) :=
  ((QM.ManyBody.rpaMatrix A B).map Complex.ofReal).mulVecLin

private def ordinary : Unit ⊕ Unit → ℂ := fun _ => Complex.I

private def generalized : Unit ⊕ Unit → ℂ :=
  Sum.elim (fun _ => Complex.I) (fun _ => -Complex.I)

private theorem stableDifference : (A - B).PosDef := by
  have h : A - B = 1 := by
    ext i j
    cases i
    cases j
    norm_num [A, B, Matrix.sub_apply, Matrix.one_apply]
  rw [h]
  exact Matrix.PosDef.one

private theorem symmetricSum : (A + B).IsSymm := by
  have h : A + B = 0 := by
    ext i j
    cases i
    cases j
    norm_num [A, B, Matrix.add_apply]
  rw [h]
  exact Matrix.isSymm_zero

private theorem ordinary_zero : f ordinary = 0 := by
  funext i
  rcases i with i | i <;> cases i <;>
    norm_num [f, QM.ManyBody.rpaMatrix, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.map_apply, A, B, ordinary, Complex.ext_iff]

private theorem generalized_image : f generalized = ordinary := by
  funext i
  rcases i with i | i <;> cases i <;>
    norm_num [f, QM.ManyBody.rpaMatrix, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.map_apply, A, B, ordinary, generalized,
      Complex.ext_iff, Complex.mul_re, Complex.mul_im]

example : generalized ∈ maxGenEigenspace f 0 ∧ generalized ∉ eigenspace f 0 := by
  have hPrimary := (rpa_complex_zero_primary_and_lift A B stableDifference symmetricSum).1
  change maxGenEigenspace f 0 = genEigenspace f 0 2 at hPrimary
  constructor
  · rw [hPrimary]
    apply (mem_genEigenspace_nat (k := 2)).mpr
    rw [LinearMap.mem_ker, zero_smul, sub_zero, pow_two, mul_apply_eq_comp,
      generalized_image, ordinary_zero]
  · intro h
    have hEq : f generalized = 0 := by simpa using (mem_eigenspace_iff.mp h)
    have hEntry := congrFun (generalized_image.symm.trans hEq) (Sum.inl ())
    simpa [ordinary] using hEntry

end CoelestisTest.Response
