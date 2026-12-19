import Coelestis.Electromagnetism.PhasorPoyntingSymmetric

/-! Check the oriented cross product and a source-free solution with arbitrary symmetric tensors. -/

set_option autoImplicit false

namespace CoelestisTest.Electromagnetism

open Coelestis.Electromagnetism Matrix

local notation "R3" => EuclideanSpace ℝ (Fin 3)

example (x : R3) :
    phasorPoynting (fun _ => ![1, 0, 0]) (fun _ => ![0, 1, 0]) x 2 = 1 := by
  norm_num [phasorPoynting, cross_apply]

example (x : R3) (ω : ℝ) (ε μ : Matrix (Fin 3) (Fin 3) ℝ) (hε : εᵀ = ε) (hμ : μᵀ = μ) :
    (phasorDiv (phasorPoynting (fun _ => 0) (fun _ => 0)) x).re = 0 := by
  have h0 : phasorCurl (fun _ => (0 : Fin 3 → ℂ)) x = 0 := by
    ext j
    fin_cases j <;> simp [phasorCurl, phasorPartial]
  simpa using phasor_poynting_symmetric_source_balance ω ε μ (fun _ => 0) (fun _ => 0) (fun _ => 0)
    x hε hμ (differentiableAt_const _) (differentiableAt_const _) (by simp [h0]) (by simp [h0])

end CoelestisTest.Electromagnetism
