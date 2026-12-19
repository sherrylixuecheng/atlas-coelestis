import Coelestis.Elasticity.EshelbyExteriorNavier

/-! EA-14 · Constant linear shear has zero Laplacian. -/

set_option autoImplicit false

namespace Coelestis.Elasticity

example (E : Fin 3 → Fin 3 → ℝ) (x : Fin 3 → ℝ) (i : Fin 3)
    (hSym : ∀ i j, E i j = E j i) (hTr : ∑ j, E j j = 0) :
    (∑ j, deriv (fun t => deriv (fun z => eshelbyShearDisplacement E (fun _ => 1)
      (fun _ => 0) (eshelbyShearCoordinateLine (eshelbyShearCoordinateLine x j t) j z) i) 0) 0) = 0 := by
  rw [eshelby_exterior_shear_laplacian E (fun _ => 1) (fun _ => 0) x i hSym hTr
    (by fun_prop) (by fun_prop) (by simp) (by simp)]
  simp

end Coelestis.Elasticity
