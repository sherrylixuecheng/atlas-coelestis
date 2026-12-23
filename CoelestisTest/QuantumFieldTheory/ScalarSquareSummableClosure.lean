import Coelestis.QuantumFieldTheory.ScalarSquareSummableClosure

/-!
# QF-108 · Tests for the closure of the square-summable scalar field

* Witness: for every smearing `a`, the zero input gives the graph point `(0, 0)`, so the graph
  closure is nonempty; feeding it to `scalar_square_summable_field_closable` shows that any closure
  point over the input `0` has output `0`.
* Known answer: the vacuum-to-one-particle matrix element of the mode field is `a`, which checks
  the conjugation convention of `scalar_number_mode_field_coordinate_star`.
-/

set_option autoImplicit false

open Coelestis.QuantumFieldTheory
open scoped Classical ENNReal

namespace CoelestisTest.QuantumFieldTheory

private theorem zero_mem_graph_closure (a : lp (fun _ : ℕ => ℂ) 2) :
    ((0, 0) : lp (fun _ : ℕ →₀ ℕ => ℂ) 2 × lp (fun _ : ℕ →₀ ℕ => ℂ) 2) ∈
      closure (Set.range fun v => (scalarOccupationEmbed ℕ v, scalarSquareSummableField a v)) := by
  apply subset_closure
  refine ⟨0, ?_⟩
  simp [scalarSquareSummableField, scalarFiniteInputModeField]

/-- Closability applied: every closure point over the input `0` has output `0`. -/
example (a : lp (fun _ : ℕ => ℂ) 2) (y : lp (fun _ : ℕ →₀ ℕ => ℂ) 2)
    (hy : ((0 : lp (fun _ : ℕ →₀ ℕ => ℂ) 2), y) ∈
      closure (Set.range fun v => (scalarOccupationEmbed ℕ v, scalarSquareSummableField a v))) :
    y = 0 :=
  scalar_square_summable_field_closable a 0 y 0 hy (zero_mem_graph_closure a)

example (a : ℂ) (i : ℕ) :
    star (scalarNumberModeField a (Finsupp.single i 1) i 0) = a := by
  rw [← scalar_number_mode_field_coordinate_star a 0 (Finsupp.single i 1) i]
  simp [scalarNumberModeField, BosonicLean.Fock.sqrtC, lp.single_apply_self]

end CoelestisTest.QuantumFieldTheory
