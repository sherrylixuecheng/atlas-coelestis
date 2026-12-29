import Coelestis.Thermodynamics.CoolingRealLineUnitary
import CoelestisTest.Thermodynamics.CoolingRealLineMeasureWeight

set_option autoImplicit false
open Finset MeasureTheory
open scoped Kronecker MatrixOrder ComplexOrder Matrix FourierTransform
namespace Coelestis.Thermodynamics

/-! Round-18 tests. (1) Round 15's protocol with a genuine density part (`ν = δ_0 + Lebesgue on
`(0,∞)`, `u_ξ` a phase) is onto and unitary. (2) Known answer for the converse: the atom
`ν = δ_0`, `A_0 = 2·1` has symbol `u_ξ = 2·1` for every `ξ`, which is not unitary, so `U = 2`
is not an isometry. (3) Known answer for the adjoint: the reflected protocol of `δ_0`, `2·1`
has symbol `2·1` again. -/

theorem r18_meas_surjective :
    Function.Surjective (moMeasOp r15Nu (r15A (Y := Fin 2 × Fin 2))) :=
  mo_meas_op_surjective r15Nu _ r15_entry_integrable r15_unitary

theorem r18_meas_unitary :
    (∀ Φ : Fin 2 × Fin 2 → MoWeightL2,
      ∑ y, ‖moMeasOp r15Nu (r15A (Y := Fin 2 × Fin 2)) Φ y‖ ^ 2 = ∑ x, ‖Φ x‖ ^ 2) ∧
      Function.Surjective (moMeasOp r15Nu (r15A (Y := Fin 2 × Fin 2))) :=
  (mo_meas_unitary_iff r15Nu _ r15_entry_integrable).1 r15_unitary

/-- The doubling protocol `A_t = 2·1` (only its value at the atom `t = 0` matters). -/
noncomputable def r18A (_t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

theorem r18_entry_integrable (y x : Fin 2) :
    Integrable (fun t => r18A t y x) (Measure.dirac (0 : ℝ)) :=
  integrable_const _

/-- Known answer: `u_ξ = 2·1` for every `ξ`. -/
theorem r18_block (ξ : ℝ) :
    moMeasBlock (Measure.dirac (0 : ℝ)) r18A ξ = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext y x
  simp only [moMeasBlock, moMeasSymbol, Matrix.of_apply, integral_dirac, zero_mul, neg_zero,
    mo_chi_zero, one_mul, r18A]

/-- Known answer for the adjoint: the reflected protocol of `δ_0`, `2·1` has symbol
`(2·1)† = 2·1`. -/
theorem r18_adj_block (ξ : ℝ) :
    moMeasBlock (moMeasRefl (Measure.dirac (0 : ℝ))) (moMeasAdjMat r18A) ξ =
      (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [mo_meas_adj_block, r18_block, star_smul, star_one]
  norm_num

/-- Converse, known answer: `U = 2` is not an isometry, because `u_ξ = 2·1` is not unitary. -/
theorem r18_double_not_isometry :
    ¬ ∀ Φ : Fin 2 → MoWeightL2,
      ∑ y, ‖moMeasOp (Measure.dirac (0 : ℝ)) r18A Φ y‖ ^ 2 = ∑ x, ‖Φ x‖ ^ 2 := by
  intro hIso
  have h := mo_meas_unitary_of_isometry (Measure.dirac (0 : ℝ)) r18A r18_entry_integrable
    hIso 0
  rw [r18_block, Matrix.mem_unitaryGroup_iff', star_smul, star_one, Matrix.smul_mul,
    Matrix.mul_smul, mul_one, smul_smul] at h
  have h00 := congrFun (congrFun h 0) 0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  norm_num at h00

end Coelestis.Thermodynamics
