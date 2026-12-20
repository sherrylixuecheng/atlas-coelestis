import Coelestis.Electromagnetism.SilverMuellerMaxwellCutoff

/-!
# EL-46 · Maxwell cutoff reciprocity tests

The zero fields and sources satisfy every premise at unit frequency and
unit vacuum coefficients. A constant electric field with no magnetic
component gives an independent value of the radiation residual.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory Filter Matrix
open scoped Topology

local notation "R3" => EuclideanSpace ℝ (Fin 3)

example :
    ∫ _x : R3, (((0 : Fin 3 → ℂ) ⬝ᵥ 0) - ((0 : Fin 3 → ℂ) ⬝ᵥ 0)) = 0 := by
  refine lorentz_reciprocity_maxwell_of_silver_mueller_decay 1 1 1 one_pos one_pos
    (fun _ => 1) (fun _ => 1)
    (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ => 0)
    ?_ ?_ contDiff_const contDiff_const contDiff_const contDiff_const
    ?_ ?_ ?_ ?_ ?_ ?_ 0 (fun _ => 0) tendsto_const_nhds ?_ ?_
  · simp
  · simp
  · exact HasCompactSupport.zero
  · exact HasCompactSupport.zero
  · intro x
    simp [phasorCurl, phasorPartial]
  · intro x
    simp [phasorCurl, phasorPartial]
  · intro x
    simp [phasorCurl, phasorPartial]
  · intro x
    simp [phasorCurl, phasorPartial]
  · exact Eventually.of_forall fun R x hx => by simp
  · exact Eventually.of_forall fun R x hx => by
      simp [silverMuellerResidual]

example (x : R3) :
    silverMuellerResidual 2 3 (fun _ => ![1, 0, 0]) (fun _ => 0) x = ![2, 0, 0] := by
  ext i
  fin_cases i <;> norm_num [silverMuellerResidual]

end Coelestis.Electromagnetism
