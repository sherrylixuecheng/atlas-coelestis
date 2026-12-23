import Coelestis.QuantumInformation.HolevoFinitePOVM

set_option autoImplicit false
open ContinuousLinearMap InnerProductSpace Module Filter
open scoped Topology ComplexOrder InnerProductSpace
namespace Coelestis.QuantumInformation

open scoped MatrixOrder
example : let M := fun k : Fin 2 => (if k = 0 then 1 else 0 : Matrix (Fin 2) (Fin 2) ℂ)
    (holevoLift M).adjoint ∘L holevoLift M = 1 := by
  intro M
  apply holevo_lift_isometry
  · intro k
    unfold M
    split
    · exact Matrix.PosSemidef.one
    · exact Matrix.PosSemidef.zero
  · simp [M]

/-- A non-projective (unsharp) two-outcome POVM `M₀ = diag(1/3, 2/3)`,
`M₁ = diag(2/3, 1/3)` also lifts to an isometry. -/
example :
    let M := fun k : Fin 2 => (if k = 0 then Matrix.diagonal ![(1 / 3 : ℂ), 2 / 3]
      else Matrix.diagonal ![(2 / 3 : ℂ), 1 / 3])
    (holevoLift M).adjoint ∘L holevoLift M = 1 := by
  intro M
  apply holevo_lift_isometry
  · intro k
    unfold M
    split
    · exact Matrix.PosSemidef.diagonal (fun i => by fin_cases i <;> simp [Complex.le_def] <;> norm_num)
    · exact Matrix.PosSemidef.diagonal (fun i => by fin_cases i <;> simp [Complex.le_def] <;> norm_num)
  · simp only [M, Fin.sum_univ_two, Fin.isValue, if_true, one_ne_zero, if_false,
      Matrix.diagonal_add]
    rw [← Matrix.diagonal_one]
    congr 1
    ext i
    fin_cases i <;> simp <;> norm_num

end Coelestis.QuantumInformation
