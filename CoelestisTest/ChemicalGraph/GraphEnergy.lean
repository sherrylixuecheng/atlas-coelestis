import Coelestis.ChemicalGraph.GraphEnergy

/-! Regression examples for graph energy (CG-13). -/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.ChemicalGraph

open SimpleGraph in
/-- The two-vertex, one-edge graph saturates both McClelland bounds. -/
example : graphEnergy (⊤ : SimpleGraph (Fin 2)) = 2 := by
  have hm : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by
    rw [card_edgeFinset_top_eq_card_choose_two]
    decide
  have hdet : ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ).det = -1 := by
    rw [adjMatrix_top, Matrix.det_fin_two]
    norm_num
  have hsqrt : Real.sqrt (4 : ℝ) = 2 := by
    convert Real.sqrt_sq (show 0 ≤ (2 : ℝ) by norm_num) using 1
    norm_num
  have hlo := graphEnergy_mcclelland_lower (⊤ : SimpleGraph (Fin 2))
  have hhi := graphEnergy_mcclelland_upper (⊤ : SimpleGraph (Fin 2))
  rw [hm, hdet, Fintype.card_fin] at hlo
  rw [hm, Fintype.card_fin] at hhi
  apply le_antisymm
  · convert hhi using 1
    rw [show 2 * ((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) = 4 by norm_num, hsqrt]
  · convert hlo using 1
    rw [show 2 * ((1 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) *
      |(-1 : ℝ)| ^ (2 / ((2 : ℕ) : ℝ)) = 4 by norm_num, hsqrt]

/-- An edgeless singleton has zero energy, including for the singular determinant case. -/
example : graphEnergy (⊥ : SimpleGraph (Fin 1)) = 0 := by
  have hHerm := (⊥ : SimpleGraph (Fin 1)).isHermitian_adjMatrix ℝ
  have hEigen := hHerm.eigenvalues_eq_zero_iff.2 SimpleGraph.adjMatrix_bot
  change (∑ i, |hHerm.eigenvalues i|) = 0
  rw [hEigen]
  simp

end Coelestis.ChemicalGraph
