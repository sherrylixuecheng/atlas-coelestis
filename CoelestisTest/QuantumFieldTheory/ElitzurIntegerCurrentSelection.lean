import CoelestisStatements.QuantumFieldTheory.ElitzurIntegerCurrentSelection
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! Closed-loop and open-current tests with a three-vertex directed triangle. -/

set_option autoImplicit false
open MeasureTheory

namespace Coelestis.QuantumFieldTheory

-- A triangular loop with exponent two remains invariant at a vertex.
example (a : Circle) (U : Fin 3 → Circle) :
    wilsonCurrentMonomial (fun _ => 2) (wilsonCurrentRotate id ![1, 2, 0] 0 a U) =
      wilsonCurrentMonomial (fun _ => 2) U := by
  apply (wilson_current_local_invariant_iff id ![(1 : Fin 3), 2, 0]
    (fun _ => 2) 0 U).mpr _ a
  norm_num [wilsonCurrentDivergence, wilsonCurrentIncidence, Fin.sum_univ_three]

-- On the same triangle, the first two edges form a charged open current.
-- Independent normalized Haar phases realize the measure hypothesis.
example :
    let ν := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle)
    (∫ U : Fin 3 → Circle, (wilsonCurrentMonomial ![1, 1, 0] U : ℂ)
      ∂(Measure.pi (fun _ => ν))) = 0 := by
  intro ν
  letI : IsProbabilityMeasure ν :=
    ⟨by simpa only [ν, TopologicalSpace.PositiveCompacts.coe_top] using
      (Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts Circle)))⟩
  have hCharged : wilsonCurrentDivergence id ![(1 : Fin 3), 2, 0] ![1, 1, 0] 0 ≠ 0 := by
    norm_num [wilsonCurrentDivergence, wilsonCurrentIncidence, Fin.sum_univ_three]
  refine wilson_current_gauge_expectation_zero id ![(1 : Fin 3), 2, 0] ![1, 1, 0]
    0 (Measure.pi (fun _ => ν)) (fun a => ?_) hCharged
  exact measurePreserving_pi (fun _ => ν) (fun _ => ν) fun e =>
    measurePreserving_mul_left ν (a ^ wilsonCurrentIncidence id ![(1 : Fin 3), 2, 0] 0 e)

end Coelestis.QuantumFieldTheory
