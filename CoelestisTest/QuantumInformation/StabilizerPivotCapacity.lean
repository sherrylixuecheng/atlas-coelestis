import Coelestis.QuantumInformation.StabilizerPivotCapacity

/-! QI-125 tests for the pivot-capacity invariant. -/

set_option autoImplicit false
namespace Coelestis.QuantumInformation

/-- Witness: two generators pivoting on qubits 0 and 1 of three qubits. -/
example : 2 ≤ 3 := gk_pivot_capacity (Fin.castSucc : Fin 2 → Fin 3) (Fin.castSucc_injective 2)

/-- The distinct-pivot consequence on the same schedule. -/
example : (Fin.castSucc (0 : Fin 2) : Fin 3) ≠ Fin.castSucc 1 :=
  gk_pivot_ne_of_ne Fin.castSucc (Fin.castSucc_injective 2) (by decide)

/-- Known answer (pigeonhole): three generators cannot have distinct pivots on two qubits. -/
example : ¬ ∃ f : Fin 3 → Fin 2, Function.Injective f :=
  fun ⟨f, hf⟩ => absurd (gk_pivot_capacity f hf) (by decide)

end Coelestis.QuantumInformation
