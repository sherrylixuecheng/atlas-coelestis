import Coelestis.Symmetry.JahnTeller
import Mathlib.LinearAlgebra.Matrix.Notation

/-! SY-10 witnesses. A two-level off-diagonal coupling changes sign under a diagonal unitary.
The coupled levels have slopes `-1` and `1` and split even with positive elastic stiffness. -/

namespace CoelestisTest.Symmetry

open Matrix

set_option autoImplicit false

private def coupling : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

private def reversal : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨!![1, 0; 0, -1], by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]⟩

private theorem coupling_hermitian : coupling.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coupling]

private theorem coupling_active : coupling ≠ 0 := by
  intro h
  have hEntry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  norm_num [coupling] at hEntry

private theorem coupling_symmetry_average :
    ∑ g : Bool, ((cond g reversal 1 : Matrix.unitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) * coupling * star
        ((cond g reversal 1 : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  rw [Fintype.univ_bool, Finset.sum_pair (by decide : true ≠ false)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [reversal, coupling, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

-- All the instability hypotheses hold for a two-level example with E₀ = 0 and k = 1.
example := Coelestis.Symmetry.jahn_teller_block_instability (by decide : 2 ≤ Fintype.card (Fin 2))
  coupling coupling_hermitian coupling_active (fun g : Bool => cond g reversal 1)
  coupling_symmetry_average 0 1 (by norm_num)

-- At t = 1/2 the two known energies are -1/4 and 3/4.
example :
    (((1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 / 2 : ℂ) • coupling) *ᵥ ![1, -1] =
      (-1 / 4 : ℂ) • ![1, -1]) ∧
    (((1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 / 2 : ℂ) • coupling) *ᵥ ![1, 1] =
      (3 / 4 : ℂ) • ![1, 1]) := by
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [Matrix.add_mulVec, Matrix.smul_mulVec, coupling, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Pi.smul_apply]

end CoelestisTest.Symmetry
