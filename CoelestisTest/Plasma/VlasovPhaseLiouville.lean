import Coelestis.Plasma.VlasovPhaseLiouville

/-! Free streaming has unit position speed at unit velocity and zero divergence. -/

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma Coelestis.ContinuumMechanics

example : vlasovPhaseVector (fun _ _ => 0) 0 ![0, 1] = ![1, 0] := rfl

example (t : ℝ) (z : Fin 2 → ℝ) :
    materialFlowDivergence (Pi.basisFun ℝ (Fin 2))
      (vlasovPhaseVector (fun _ _ => 0)) t z = 0 :=
  vlasov_phase_divergence_zero (fun _ _ => 0) (fun _ => differentiable_const _) t z

end CoelestisTest.Plasma
