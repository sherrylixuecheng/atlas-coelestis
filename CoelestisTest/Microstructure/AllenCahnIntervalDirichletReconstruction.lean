import Coelestis.Microstructure.AllenCahnIntervalDirichletReconstruction

/-! MK-14 · The inverse of unit forcing has second derivative one and zero endpoint. -/

set_option autoImplicit false

namespace Coelestis.Microstructure

example :
    deriv (deriv (allenCahnUnitDirichletInverse (fun _ => 1))) (1 / 2) = 1 ∧
      allenCahnUnitDirichletInverse (fun _ => 1) 1 = 0 := by
  obtain ⟨_, _, hOne, hSecond⟩ :=
    allenCahn_unit_dirichlet_inverse_classical (fun _ => 1) continuous_const
  exact ⟨congrFun hSecond _, hOne⟩

end Coelestis.Microstructure
