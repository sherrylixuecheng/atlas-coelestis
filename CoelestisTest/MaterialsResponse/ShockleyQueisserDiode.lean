import Coelestis.MaterialsResponse.ShockleyQueisserDiode

/-! Concrete checks for the detailed-balance diode power model. -/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

example : (1 : ℝ) - 1 * (Real.exp (Real.log 2) - 1) = 0 := by
  exact (radiative_diode_voltage_relations 1 1 (Real.log 2) (by norm_num) (by norm_num)).1.mpr
    (by norm_num)

example : ∃ v : ℝ, 0 < v ∧ v < Real.log 2 ∧ (1 + v) * Real.exp v = 2 := by
  obtain ⟨v,hv,hu,he,_⟩ := radiative_diode_optimum 1 1 zero_lt_one zero_lt_one
  exact ⟨v,hv,by norm_num at hu; exact hu,by norm_num at he; exact he⟩

end Coelestis.MaterialsResponse
