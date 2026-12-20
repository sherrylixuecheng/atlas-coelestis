import Coelestis.SolidElectronic.WannierTimeReversalFlux

/-! A constant rank-one projector and centered momentum cell satisfy the hypotheses. -/

set_option autoImplicit false
open scoped ComplexConjugate Pointwise

namespace Coelestis.SolidElectronic

private def exampleProjector : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
  fun _ => Matrix.diagonal ![1, 0]

example (k : ℝ × ℝ) : wannierProjectorTraceCurvature exampleProjector (1, 0) (0, 1) k = 0 := by
  simp [wannierProjectorTraceCurvature, wannierProjectorDerivative, exampleProjector]

example :
    (∫ k in Set.Icc ((-1, -1) : ℝ × ℝ) (1, 1),
      wannierProjectorTraceCurvature exampleProjector (1, 0) (0, 1) k) = 0 := by
  apply wannier_time_reversal_flux_zero
  · intro i j
    exact differentiable_const _
  · intro _ i j
    fin_cases i <;> fin_cases j <;> simp [exampleProjector, Matrix.diagonal]
  · ext ⟨x, y⟩
    simp only [Set.mem_neg, Set.mem_Icc, Prod.le_def, Prod.fst_neg, Prod.snd_neg]
    constructor <;> rintro ⟨⟨hx₁, hy₁⟩, ⟨hx₂, hy₂⟩⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end Coelestis.SolidElectronic
