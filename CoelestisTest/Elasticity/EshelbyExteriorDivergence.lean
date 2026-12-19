import Coelestis.Elasticity.EshelbyExteriorDivergence

/-! # Constant displacement factors and zero eigenstrain. -/
set_option autoImplicit false
namespace Coelestis.Elasticity

example (s : ℝ) : eshelbyShearDivergenceFactor (fun _ => 1) (fun _ => 0) s = 0 := by
  simp [eshelbyShearDivergenceFactor]

example (x : Fin 3 → ℝ) (i : Fin 3) :
    eshelbyShearDisplacement (fun _ _ => 0) (fun _ => 1) (fun _ => 2) x i = 0 := by
  simp [eshelbyShearDisplacement, eshelbyShearLinear, eshelbyShearQuadratic]

end Coelestis.Elasticity
