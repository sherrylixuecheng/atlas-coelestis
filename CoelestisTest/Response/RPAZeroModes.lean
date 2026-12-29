import Coelestis.Response.RPAZeroModes

/-! # RS-09 · A nontrivial zero-frequency Jordan chain

With A=1/2 and B=−1/2, the difference block is one and the sum block
vanishes. The real RPA matrix maps (1,−1) to (1,1) and then to zero. -/

set_option autoImplicit false

open Matrix Coelestis.Response
open scoped Matrix

namespace CoelestisTest.Response

private noncomputable def A : Matrix Unit Unit ℝ := diagonal fun _ => 1 / 2
private noncomputable def B : Matrix Unit Unit ℝ := diagonal fun _ => -(1 / 2 : ℝ)
private def ordinaryMode : Unit ⊕ Unit → ℝ := Sum.elim (fun _ => 1) (fun _ => 1)
private def generalizedMode : Unit ⊕ Unit → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)

private theorem hSone : A - B = 1 := by
  ext i j
  cases i
  cases j
  norm_num [A, B, Matrix.sub_apply, Matrix.one_apply]

private theorem hPzero : A + B = 0 := by
  ext i j
  cases i
  cases j
  norm_num [A, B, Matrix.add_apply]

private theorem ordinary_zero : QM.ManyBody.rpaMatrix A B *ᵥ ordinaryMode = 0 := by
  funext j
  rcases j with j | j <;> cases j <;>
    norm_num [QM.ManyBody.rpaMatrix, Matrix.fromBlocks_mulVec, A, B, ordinaryMode,
      Matrix.neg_mulVec, Matrix.mulVec_diagonal, Function.comp_apply]

/-- The mode is genuinely generalized and lies in all zero kernels
from the second power onward. -/
example :
    QM.ManyBody.rpaMatrix A B *ᵥ generalizedMode = ordinaryMode ∧
      (∀ n : ℕ, 2 ≤ n → (QM.ManyBody.rpaMatrix A B ^ n) *ᵥ generalizedMode = 0) ∧
      QM.ManyBody.rpaMatrix A B *ᵥ generalizedMode ≠ 0 := by
  have hS : (A - B).PosDef := by rw [hSone]; exact Matrix.PosDef.one
  have hP : (A + B).IsSymm := by rw [hPzero]; exact Matrix.isSymm_zero
  have hOrdinary : ordinaryMode ≠ 0 := by
    intro h
    have hEntry := congrFun h (Sum.inl ())
    norm_num [ordinaryMode] at hEntry
  obtain ⟨hLift, hSquare, _⟩ := rpa_zero_mode_length_two_lift A B hS ordinaryMode ordinary_zero hOrdinary
  have hW : (A - B)⁻¹ *ᵥ rpaAmplitudeSum ordinaryMode = (fun _ : Unit => 2) := by
    rw [hSone, inv_one, one_mulVec]
    funext i
    norm_num [rpaAmplitudeSum, ordinaryMode, Function.comp_apply]
  have hLiftEq : Sum.elim (fun i => ((A - B)⁻¹ *ᵥ rpaAmplitudeSum ordinaryMode) i / 2)
      (fun i => -(((A - B)⁻¹ *ᵥ rpaAmplitudeSum ordinaryMode) i / 2)) = generalizedMode := by
    rw [hW]
    funext j
    rcases j with j | j <;> norm_num [generalizedMode]
  rw [hLiftEq] at hLift hSquare
  have hAll := (rpa_zero_generalized_kernels A B hS hP).2.2
  exact ⟨hLift, fun n hn => (hAll n hn generalizedMode).mpr hSquare,
    fun h => hOrdinary (hLift.symm.trans h)⟩

end CoelestisTest.Response
