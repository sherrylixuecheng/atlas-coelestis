import Coelestis.MeanField.Hartree
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Two particles on two sites, with a nonzero on-site interaction (MF-01). -/

namespace CoelestisTest.MeanField

open Matrix Coelestis.MeanField

private def zeroH : Matrix (Fin 2) (Fin 2) ℝ := 0

private def interaction : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 5]

private def occupied : Fin 2 → Fin 2 → ℝ := fun _ => ![1, 0]

private theorem normalized (i : Fin 2) : occupied i ⬝ᵥ occupied i = 1 := by
  norm_num [occupied, dotProduct, Fin.sum_univ_two]

/-- Both factors are normalized and solve the direct-field equations with a nonzero orbital energy. -/
example : (∀ i, occupied i ⬝ᵥ occupied i = 1) ∧
    hartreeStationary zeroH interaction occupied := by
  refine ⟨normalized, (hartreeStationary_iff zeroH interaction
    (by simp [zeroH]) (isSymm_diagonal _) occupied normalized).2 ?_⟩
  intro i
  refine ⟨2, ?_⟩
  funext x
  fin_cases i <;> fin_cases x <;>
    norm_num [hartreeField, zeroH, interaction, occupied, Fin.univ_succ, Fin.sum_univ_two,
      diagonal_apply, mulVec_diagonal]

/-- Two co-located factors incur one pair interaction. Moving either factor to the other
site removes that interaction. -/
example : hartreeEnergy zeroH interaction occupied = 2 ∧
    hartreeEnergy zeroH interaction (Function.update occupied 0 ![0, 1]) = 0 := by
  constructor <;>
    norm_num [hartreeEnergy, zeroH, interaction, occupied, hartreePair, Fin.sum_univ_two,
      diagonal_apply, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]

end CoelestisTest.MeanField
