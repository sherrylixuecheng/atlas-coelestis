import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Spin little group of a null momentum (QF-02 supplement)

The canonical future null momentum is represented by a nonzero rank-one
Hermitian matrix in the two-spinor model. Its stabilizer under
`P ↦ A P A†` in SL(2,ℂ) consists of upper-triangular matrices with
unit-modulus first diagonal entry, conjugate second diagonal entry, and
unrestricted upper-right entry. The induced irreducible representations
and classification of every momentum orbit remain open.
-/

open Matrix MatrixGroups

namespace Coelestis.QuantumFieldTheory

set_option autoImplicit false


/-- Canonical future null momentum in the Hermitian spinor model. -/
def spinNullMomentum : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

/-- Entrywise classification of the spin little group at the canonical null momentum. -/
theorem spinNullMomentum_stabilizer_iff (A : SL(2, ℂ)) :
    A.val * spinNullMomentum * A.valᴴ = spinNullMomentum ↔
      A.val 1 0 = 0 ∧ A.val 0 0 * star (A.val 0 0) = 1 ∧
        A.val 1 1 = star (A.val 0 0) := by
  have hEntry (i j : Fin 2) :
      (A.val * spinNullMomentum * A.valᴴ) i j = A.val i 0 * star (A.val j 0) := by
    simp [spinNullMomentum, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  constructor
  · intro h
    have hd := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) h
    simp only [hEntry] at hd
    change A.val 1 0 * star (A.val 1 0) = 0 at hd
    have hLower : A.val 1 0 = 0 := by
      rcases mul_eq_zero.mp hd with hzero | hzero
      · exact hzero
      · simpa using congrArg star hzero
    have hUnit := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
    simp only [hEntry] at hUnit
    change A.val 0 0 * star (A.val 0 0) = 1 at hUnit
    have hDet : A.val 0 0 * A.val 1 1 = 1 := by
      simpa only [Matrix.det_fin_two, hLower, mul_zero, sub_zero] using
        SpecialLinearGroup.det_coe A
    have hNonzero : A.val 0 0 ≠ 0 := by
      intro hz
      simp [hz] at hUnit
    exact ⟨hLower, hUnit, mul_left_cancel₀ hNonzero (hDet.trans hUnit.symm)⟩
  · rintro ⟨hLower, hUnit, _⟩
    ext i j
    rw [hEntry]
    fin_cases i <;> fin_cases j <;> simp_all [spinNullMomentum]

/-- Null stabilizers with unit diagonal act by complex translations and compose by addition. -/
theorem spinNullMomentum_translation_comp (z w : ℂ) :
    (!![1, z; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, w; 0, 1] =
      !![1, z + w; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]
end Coelestis.QuantumFieldTheory
