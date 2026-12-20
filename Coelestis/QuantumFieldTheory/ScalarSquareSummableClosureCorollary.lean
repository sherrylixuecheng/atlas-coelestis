import Coelestis.QuantumFieldTheory.ScalarSquareSummableClosure
namespace Coelestis.QuantumFieldTheory
set_option autoImplicit false
/-- The square-summable field graph is single-valued on every closure fibre. -/
theorem scalar_square_summable_field_unique_output {ι : Type*}
    (a : lp (fun _ : ι => ℂ) 2) (x y z : lp (fun _ : ι →₀ ℕ => ℂ) 2)
    (hy : (x, y) ∈ closure (Set.range fun v =>
      (scalarOccupationEmbed ι v, scalarSquareSummableField a v)))
    (hz : (x, z) ∈ closure (Set.range fun v =>
      (scalarOccupationEmbed ι v, scalarSquareSummableField a v))) : y = z := by
  exact scalar_square_summable_field_closable a x y z hy hz
end Coelestis.QuantumFieldTheory
