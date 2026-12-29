import Coelestis.SolidElectronic.WannierProjectedGram

/-! # BS-67 · Tests for the projected rank-two frame

The constant rank-two projector and the coordinate seed satisfy the theorem
on a proper open complex strip in two momentum dimensions. A complex shear
example checks the reflected Gram residual on real momentum.
-/

set_option autoImplicit false

open Complex Matrix

namespace Coelestis.SolidElectronic.WannierProjectedGramTest

private def P (_ : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := 1

private noncomputable def U (i j : Fin 2) : C(UnitAddTorus (Fin 2), ℂ) :=
  ContinuousMap.const _ ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)

private def strip : Set (Fin 2 → ℂ) := {z | |(z 0).im| < 1}

example : ∃ (t : Set (Fin 2 → ℂ)) (V : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ),
    IsOpen t ∧ t ⊆ strip ∧ (∀ x : Fin 2 → ℝ, (fun i => (x i : ℂ)) ∈ t) ∧
    (∀ z j, V (Function.update z j (z j + 2 * Real.pi)) = V z) ∧
    (∀ i j, DifferentiableOn ℂ (fun z => V z i j) t) ∧
    ∀ x : Fin 2 → ℝ, (V (fun i => x i))ᴴ * V (fun i => x i) = 1 ∧
      (V (fun i => x i)).mulVecLin.range = (P (fun i => x i)).mulVecLin.range := by
  refine wannier_projected_orthonormal_rank_two P U one_pos one_pos ?_ ?_ ?_ ?_ ?_
    (fun _ _ => rfl) strip ?_ ?_ (fun _ _ => differentiableOn_const _)
  · intro x
    simp [P]
  · intro x
    simp [P, rank_one]
  · intro x
    simp [P]
  · intro x w
    change 1 * ‖w‖ ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w‖
    simp
  · intro x v
    simp [P]
  · exact isOpen_lt (continuous_im.comp (continuous_apply 0)).abs continuous_const
  · intro x
    simp [strip]

example : wannierGramResidual (fun _ : Fin 2 → ℂ => ![(1 : ℂ), I])
    (fun _ => ![0, 1]) (fun _ => 0) = ![I, 1] := by
  funext i
  fin_cases i <;> simp [wannierGramResidual, wannierGramPair, Fin.sum_univ_two, Complex.I_mul_I]

end Coelestis.SolidElectronic.WannierProjectedGramTest
