import Coelestis.SolidElectronic.FormDomainStress

/-! BS-20 · A constant-energy branch on a fixed real form domain has zero stress. -/
set_option autoImplicit false
namespace Coelestis.SolidElectronic

example (i j : Fin 3) : nmStressTensor 1 (fun _ => (7 : ℝ)) i j = 0 := by
  have h := nm_form_stress_tensor (fun _ : NMStrain × ℝ => (7 : ℝ)) Set.univ
    (fun _ => (1 : ℝ)) 1 zero_lt_one (by fun_prop) (by simp) (by simp) (by fun_prop) i j
  simpa using h

end Coelestis.SolidElectronic
