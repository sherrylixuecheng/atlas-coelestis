import Coelestis.DefectsDiffusion.Electromigration
set_option autoImplicit false
namespace Coelestis.DefectsDiffusion
/-- Human reference: linear stress profiles in the Blech electromigration
balance, https://doi.org/10.1016/0001-6160(77)90226-4. -/
theorem electromigration_stress_parent_assembly (Ω σc σa L x : ℝ) :
    HasDerivAt (fun y => Ω * linearStress σc σa L y) (Ω * ((σa - σc) / L)) x :=
  hasDerivAt_stressForce Ω σc σa L x
end Coelestis.DefectsDiffusion
