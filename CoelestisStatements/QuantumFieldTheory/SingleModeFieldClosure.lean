import CoelestisStatements.QuantumFieldTheory.SingleModeFieldCore

/-!
# QF-01 · Closability of the unbounded single-mode scalar field

In the occupation realization the oscillator field is a Jacobi operator.
Its true core action agrees coordinate by coordinate with a maximal
Jacobi graph on square-summable amplitudes. This graph is closed since
each coordinate equation is continuous, and its vertical fiber at zero
is trivial. Therefore the graph closure of the densely defined field
is single valued. Essential self-adjointness and continuum modes are
outside this result.
-/

set_option autoImplicit false
open BosonicLean.Fock
open scoped ENNReal

namespace Coelestis.QuantumFieldTheory

/-- The tridiagonal coefficient formula for the field on the finite-particle core. -/
theorem single_mode_field_coordinate (v : ℕ →₀ ℂ) (n : ℕ) :
    singleModeEmbed (singleModeField v) n =
      sqrtC (n + 1) * v (n + 1) + sqrtC n * v (n - 1) := by
  sorry

/-- Coordinate constraints define a closed maximal graph for the single-mode field. -/
theorem single_mode_field_maximal_graph_closed :
    IsClosed {p : SingleModeHilbert × SingleModeHilbert | ∀ n : ℕ,
      p.2 n = sqrtC (n + 1) * p.1 (n + 1) + sqrtC n * p.1 (n - 1)} := by
  sorry

/-- The closure of the oscillator core graph is single valued. -/
theorem single_mode_field_closure_single_valued (x y z : SingleModeHilbert)
    (hy : (x, y) ∈ closure (Set.range fun v =>
      (singleModeEmbed v, singleModeEmbed (singleModeField v))))
    (hz : (x, z) ∈ closure (Set.range fun v =>
      (singleModeEmbed v, singleModeEmbed (singleModeField v)))) :
    y = z := by
  sorry

end Coelestis.QuantumFieldTheory
