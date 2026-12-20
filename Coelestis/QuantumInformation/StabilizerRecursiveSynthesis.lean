import Coelestis.QuantumInformation.StabilizerPivotEliminationStep
import Coelestis.QuantumInformation.StabilizerMultiPivotAssembly

/-!
# QI-125 · Recursive finite synthesis

The plan records a decreasing unresolved set together with the row circuits
that are applied during elimination.  The terminal condition connects the
finite descent argument to the simultaneous pivot assembly.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

structure RecursivePivotPlan (m n : ℕ) where
  gens : Fin m → ZMod 4 × (Fin n → Fin 4)
  pivots : Fin m → Fin n
  circuits : Fin m → List (GkGate n)
  unresolved : Finset (Fin m)
  nonzero : ∀ i, ∃ j, (gens i).2 j ≠ 0
  step : ∀ i, gkCircuitUpdate (circuits i) (gens i) =
    ((gens i).1, Function.update (fun _ => (0 : Fin 4)) (pivots i) 3)
  rawPreserve : ∀ i j, i ≠ j → gkCircuitUpdate (circuits j) (gens i) = gens i
  preserve : ∀ i j, i ≠ j →
    gkCircuitUpdate (circuits j)
      ((gens i).1, Function.update (fun _ => (0 : Fin 4)) (pivots i) 3) =
      ((gens i).1, Function.update (fun _ => (0 : Fin 4)) (pivots i) 3)
  schedule : ℕ → PivotEliminationStep m
  schedule_zero : (schedule 0).unresolved = unresolved
  schedule_decreasing : ∀ k, (schedule (k + 1)).unresolved.card <
    (schedule k).unresolved.card
  schedule_bound : (schedule 0).unresolved.card ≤ m

theorem RecursivePivotPlan.terminates (P : RecursivePivotPlan m n) :
    ∃ k ≤ m, (P.schedule k).unresolved = ∅ := by
  exact PivotEliminationStep.unresolved_empty_after P.schedule
    P.schedule_decreasing P.schedule_bound

theorem RecursivePivotPlan.synthesize (P : RecursivePivotPlan m n) :
    ∃ G : List (GkGate n), G.length ≤ m * (5 * n) ∧
      ∀ i, gkCircuitUpdate G (P.gens i) =
        ((P.gens i).1, Function.update (fun _ => (0 : Fin 4)) (P.pivots i) 3) := by
  exact gk_multi_pauli_pivot_assembly P.gens P.pivots P.circuits P.step P.rawPreserve P.preserve

end Coelestis.QuantumInformation
