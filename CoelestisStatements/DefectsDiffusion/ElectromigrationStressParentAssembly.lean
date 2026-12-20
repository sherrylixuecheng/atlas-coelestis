import CoelestisStatements.DefectsDiffusion.Electromigration
import Mathlib
set_option autoImplicit false
namespace Coelestis.DefectsDiffusion
theorem electromigration_stress_parent_assembly (Ω σc σa L x : ℝ) :
    HasDerivAt (fun y => Ω * linearStress σc σa L y) (Ω * ((σa - σc) / L)) x := by
  exact hasDerivAt_stressForce Ω σc σa L x
end Coelestis.DefectsDiffusion
