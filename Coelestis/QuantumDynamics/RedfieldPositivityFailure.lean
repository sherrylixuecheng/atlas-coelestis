import Coelestis.QuantumDynamics.Redfield
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# QD-12 · The nonsecular Redfield generator does not preserve positivity to first order

Basis `(e, g)`, coupling `A = σₓ` and integrated coupling `K = σ₋ + ½ σ₊`, that is
`Re Γ(ω) = 1` and `Re Γ(-ω) = ½`: detailed balance at a finite temperature, no Lamb-shift part.
For the pure state `ψ = (3/5, 4/5)` the generator output is `diag(-2/25, 2/25)`. Hence
`ρ + t L(ρ)` has determinant `-(14 t + 4 t²)/625 < 0` for every `t > 0`, although it is
Hermitian with unit trace and `ρ` is a density matrix. The diagonal entry of `L(ρ)` in the
state `(-4/5, 3/5)` orthogonal to `ψ` is `-14/625`.

This refutes the reading of QD-12.3 in which trace and Hermiticity preservation are strengthened
to positivity. All hypotheses of QD-12.3 hold. Not formalized here: the passage to the semigroup
`exp(tL)`, which follows from the same negative first-order rate; and the secular generator.
Catalogue id: QD-12. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

open Matrix
open scoped ComplexOrder

/-- System coupling `σₓ`. -/
def thermalCoupling : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Integrated bath-weighted coupling `σ₋ + ½ σ₊`. -/
noncomputable def thermalIntegrated : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1 / 2; 1, 0]

/-- Projection on `(3/5, 4/5)`. -/
noncomputable def tiltedPureState : Matrix (Fin 2) (Fin 2) ℂ :=
  !![9 / 25, 12 / 25; 12 / 25, 16 / 25]

private theorem thermalIntegrated_conjTranspose :
    thermalIntegratedᴴ = !![0, 1; 1 / 2, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [thermalIntegrated, conjTranspose_apply]

/-- The generator output at the tilted pure state. -/
theorem redfieldTerm_tilted :
    redfieldTerm thermalCoupling thermalIntegrated tiltedPureState =
      !![-(2 / 25), 0; 0, 2 / 25] := by
  unfold redfieldTerm
  rw [thermalIntegrated_conjTranspose]
  unfold thermalCoupling thermalIntegrated tiltedPureState
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- The tilted state is a density matrix. -/
theorem tiltedPureState_density : tiltedPureState.PosSemidef ∧ tiltedPureState.trace = 1 := by
  constructor
  · have hOuter : tiltedPureState =
        vecMulVec ![(3 / 5 : ℂ), 4 / 5] (star ![(3 / 5 : ℂ), 4 / 5]) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [tiltedPureState, vecMulVec_apply] <;> norm_num
    rw [hOuter]
    exact posSemidef_vecMulVec_self_star _
  · simp [tiltedPureState, Matrix.trace, Fin.sum_univ_two]
    norm_num

/-- First-order evolution leaves the positive semidefinite cone at once. -/
theorem redfield_first_order_not_posSemidef {t : ℝ} (ht : 0 < t) :
    ¬ (tiltedPureState +
      (t : ℂ) • redfieldTerm thermalCoupling thermalIntegrated tiltedPureState).PosSemidef := by
  intro hPos
  have hDet := hPos.det_nonneg
  have hValue : (tiltedPureState +
      (t : ℂ) • redfieldTerm thermalCoupling thermalIntegrated tiltedPureState).det =
        ((-(14 * t + 4 * t ^ 2) / 625 : ℝ) : ℂ) := by
    rw [redfieldTerm_tilted, det_fin_two]
    simp [tiltedPureState]
    ring
  rw [hValue, Complex.zero_le_real] at hDet
  nlinarith [sq_nonneg t]

end Coelestis.QuantumDynamics
