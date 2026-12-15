import Coelestis.MeanField.RoothaanSCF

/-! Known Fock values and an admissible initial state for MF-12. -/

namespace CoelestisTest.MeanField

open Matrix QM.ManyBody Coelestis.MeanField
open scoped ComplexOrder

example : roothaanCoordinate 0 ∈ hfDensitySet 2 1 := by
  have hc : 1 - roothaanCoordinate 0 = roothaanCoordinate 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [roothaanCoordinate, Matrix.sub_apply, Matrix.one_apply]
  change (roothaanCoordinate 0).PosSemidef ∧ (1 - roothaanCoordinate 0).PosSemidef ∧
    (roothaanCoordinate 0).trace = 1
  rw [hc]
  refine ⟨?_, ?_, ?_⟩
  · rw [roothaanCoordinate, posSemidef_diagonal_iff]
    intro i
    split <;> simp
  · rw [roothaanCoordinate, posSemidef_diagonal_iff]
    intro i
    split <;> simp
  · norm_num [roothaanCoordinate, Matrix.trace, Fin.sum_univ_two]

example :
    fockPairing 0 roothaanAttraction (roothaanCoordinate 0) (roothaanCoordinate 1) = -1 ∧
    fockPairing 0 roothaanAttraction (roothaanCoordinate 0) (roothaanCoordinate 0) = 0 := by
  rw [(roothaan_two_mode_pairings _).1, (roothaan_two_mode_pairings _).1]
  norm_num [roothaanCoordinate]

end CoelestisTest.MeanField
