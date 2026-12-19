import Coelestis.ParticlePhysics.PartonTensor
import Mathlib.Tactic.NormNum

/-! A null incoming and outgoing pair at Bjorken x = 1/2 and a nonzero tensor component. -/

namespace CoelestisTest.ParticlePhysics

open Coelestis.ParticlePhysics

private def momentum (t z : ℝ) : Fin 1 ⊕ Fin 3 → ℝ := Sum.elim (fun _ => t) ![0, 0, z]

example : transverseDISTensor (momentum 1 1) (momentum 0 (-1)) 2 2
    (.inr 0) (.inr 0) = 2 := by
  norm_num [transverseDISTensor, disDot, momentum, minkowskiMatrix.as_diagonal,
    Fintype.sum_sum_type, Fin.sum_univ_succ, Matrix.diagonal_apply]

example :
    (4 : ℝ) • spinHalfPartonNumerator (momentum (1/2) (1/2)) (momentum (1/2) (-1/2)) =
      transverseDISTensor (momentum 1 1) (momentum 0 (-1)) 2 2 := by
  have h := spin_half_parton_tensor_decomposition
    (momentum 1 1) (momentum 0 (-1)) (1/2) (fun _ => 4)
  have hK : (fun μ => (1 / 2 : ℝ) * momentum 1 1 μ) = momentum (1/2) (1/2) := by
    funext μ
    rcases μ with ⟨μ⟩ | ⟨μ⟩
    · simp [momentum]
    · fin_cases μ <;> norm_num [momentum]
  have hOut : (fun μ => (1 / 2 : ℝ) * momentum 1 1 μ + momentum 0 (-1) μ) =
      momentum (1/2) (-1/2) := by
    funext μ
    rcases μ with ⟨μ⟩ | ⟨μ⟩
    · simp [momentum]
    · fin_cases μ <;> norm_num [momentum]
  rw [hOut, hK] at h
  norm_num [disDot, momentum, minkowskiMatrix.as_diagonal, Fintype.sum_sum_type,
    Fin.sum_univ_succ, Matrix.diagonal_apply] at h ⊢
  exact h

end CoelestisTest.ParticlePhysics
