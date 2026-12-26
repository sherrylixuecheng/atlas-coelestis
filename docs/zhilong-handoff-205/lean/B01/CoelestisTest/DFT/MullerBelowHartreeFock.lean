import Coelestis.DFT.MullerBelowHartreeFock

/-! One mode with unit interaction: the exchange form is half the product of the entries, and the
hypotheses hold at full occupation. Draft author: Claude Opus 5.6. Unbuilt. -/

namespace CoelestisTest.DFT

open Matrix Coelestis.DFT
open scoped ComplexOrder MatrixOrder

/-- Known answer for the exchange form. -/
example : exchangeForm (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) 1 1 = 1 / 2 := by
  norm_num [exchangeForm, Fin.sum_univ_one, Matrix.one_apply]

/-- The hypotheses hold together with a zero interaction and a full mode. -/
example : mullerEnergy (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 1 ≤
    QM.ManyBody.hfEnergy (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 1 := by
  refine mullerEnergy_le_hfEnergy 1 0 (fun A B _ _ => by simp [exchangeForm]) PosSemidef.one ?_
  have h : CFC.sqrt (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1 :=
    CFC.sqrt_unique (mul_one 1) (Matrix.nonneg_iff_posSemidef.mpr PosSemidef.one)
  rw [h, sub_self]
  exact PosSemidef.zero

end CoelestisTest.DFT
