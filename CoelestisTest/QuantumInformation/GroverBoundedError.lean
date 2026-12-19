import Coelestis.QuantumInformation.GroverBoundedError

open Coelestis.QuantumInformation

open FQChem.Complexity.SearchOptimality

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (q m : Labels 4 E) {x : E} (hx : ‖x‖ = 1) (g : List (E ≃ₗᵢ[ℂ] E))
    (hp : ∀ i : Fin 4, 1 ≤ ‖(m.space i).starProjection (run q x i g)‖ ^ 2) :
    Real.sqrt 4 * (Real.pi / 2) ≤ (2 * g.length + 1) * (Real.pi / 2) := by
  simpa using grover_bounded_error_lower q m hx g hp
