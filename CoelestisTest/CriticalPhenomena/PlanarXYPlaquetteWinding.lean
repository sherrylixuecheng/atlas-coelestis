import CoelestisStatements.CriticalPhenomena.PlanarXYPlaquetteWinding

/-! Four successive quarter-turns around a plaquette realize winding one. -/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CriticalPhenomena

private noncomputable def θ : Fin 4 → ℝ := ![0, 1 / 4, 1 / 2, 3 / 4]

example : planarXYPlaquetteWinding θ = 1 ∧ 2 ≤ planarXYPlaquetteEnergy θ := by
  have hInc (i : Fin 4) : planarXYPlaquetteIncrement θ i = 1 / 4 := by
    unfold planarXYPlaquetteIncrement
    apply (toIcoMod_eq_iff (by norm_num : (0 : ℝ) < 1)).2
    refine ⟨by norm_num [Set.mem_Ico], ?_⟩
    refine ⟨if i = 3 then -1 else 0, ?_⟩
    fin_cases i <;> norm_num [θ, zsmul_eq_mul]
  have h := planarXY_plaquette_increment_sum θ
  have hCast : (planarXYPlaquetteWinding θ : ℝ) = 1 := by
    norm_num [hInc, Fin.sum_univ_four] at h
    exact h.symm
  refine ⟨by exact_mod_cast hCast, ?_⟩
  have hEnergy := planarXY_plaquette_energy_lower θ
  simpa [hCast] using hEnergy

end Coelestis.CriticalPhenomena
