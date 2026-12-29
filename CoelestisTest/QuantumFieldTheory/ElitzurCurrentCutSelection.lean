import Coelestis.QuantumFieldTheory.ElitzurCurrentCutSelection
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# QF-29 · A current crossing a single bridge

On the oriented path 0 → 1 → 2, use power three on each edge.
The cuts {0,1} and {2} see the same current with opposite signs.
Independent normalized Haar phases supply the gauge-invariant law.
-/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.QuantumFieldTheory

private def pathSource : Fin 2 → Fin 3 := ![0, 1]
private def pathTarget : Fin 2 → Fin 3 := ![1, 2]
private def leftSide : Finset (Fin 3) := {0, 1}

example : wilsonCurrentCutFlux pathSource pathTarget (fun _ => 3) leftSide = 3 := by
  decide

example : wilsonCurrentCutFlux pathSource pathTarget (fun _ => 3) {2} = -3 := by
  decide

example :
    let ν := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle)
    (∫ U : Fin 2 → Circle, (wilsonCurrentMonomial (fun _ => 3) U : ℂ)
      ∂(Measure.pi (fun _ => ν))) = 0 := by
  intro ν
  letI : IsProbabilityMeasure ν :=
    ⟨by simpa only [ν, TopologicalSpace.PositiveCompacts.coe_top] using
      (Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts Circle)))⟩
  refine wilson_current_cut_bridge_expectation_zero pathSource pathTarget (fun _ => 3) leftSide 1
    (Measure.pi (fun _ => ν)) (by decide) (by decide) (by decide) (fun v _ a => ?_)
  exact measurePreserving_pi (fun _ => ν) (fun _ => ν) fun e =>
    measurePreserving_mul_left ν (a ^ wilsonCurrentIncidence pathSource pathTarget v e)

end Coelestis.QuantumFieldTheory
