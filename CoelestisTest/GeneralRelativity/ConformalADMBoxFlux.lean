import Coelestis.GeneralRelativity.ConformalADMBoxFlux

/-! Known-answer checks for `ConformalADMBoxFlux`. -/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

example (x : Fin 3 → ℝ) (i : Fin 3) :
    (∑ j, conformalPartial (conformalMetricComponent (fun _ => 1) i j) j x) -
      ∑ j, conformalPartial (conformalMetricComponent (fun _ => 1) j j) i x = 0 := by
  rw [conformal_adm_integrand _ _ (differentiableAt_const _) i]
  simp [conformalPartial]

end Coelestis.GeneralRelativity
