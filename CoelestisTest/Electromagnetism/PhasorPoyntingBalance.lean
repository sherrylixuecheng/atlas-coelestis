import Coelestis.Electromagnetism.PhasorPoyntingBalance

/-! A stationary magnetic-free field has zero real power and source work. -/

set_option autoImplicit false

namespace CoelestisTest.Electromagnetism

open Coelestis.Electromagnetism
open scoped Matrix

local notation "R3" => EuclideanSpace ℝ (Fin 3)

example (A : Fin 3 → ℂ) (x : R3) :
    phasorPoynting (fun _ => A) (fun _ => 0) x = 0 := by
  ext j
  fin_cases j <;> simp [phasorPoynting, cross_apply]

example (A : Fin 3 → ℂ) (x : R3) :
    (phasorDiv (phasorPoynting (fun _ => A) (fun _ => 0)) x).re = 0 := by
  have hA : phasorCurl (fun _ => A) x = 0 := by
    ext j
    fin_cases j <;> simp [phasorCurl, phasorPartial]
  have h0 : phasorCurl (fun _ => (0 : Fin 3 → ℂ)) x = 0 := by
    ext j
    fin_cases j <;> simp [phasorCurl, phasorPartial]
  simpa using phasor_poynting_source_balance 0 1 1 (fun _ => A) (fun _ => 0) (fun _ => 0) x
    (differentiableAt_const _) (differentiableAt_const _) (by simpa using hA) (by simpa using h0)

end CoelestisTest.Electromagnetism
