import FQChem.Complexity.SearchOptimality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# QI-101 · Finite bounded-error lower bound for single-marked-item search

A fixed success threshold p>0 for every label implies average success at least
p. Apply the imported success-angle estimate and bound the input angle by
(π/2)/√N using concavity of sin on [0,π/2]. This gives an explicit Ω(√N)
query count for all N>0 and every fixed threshold p in (0,1].
-/

namespace Coelestis.QuantumInformation

open FQChem.Complexity.SearchOptimality

/-- Uniform per-label success p forces a finite square-root query lower bound. -/
theorem grover_bounded_error_lower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {N : ℕ} [NeZero N] (q m : Labels N E) {x : E} (hx : ‖x‖ = 1)
    (g : List (E ≃ₗᵢ[ℂ] E)) {p : ℝ}
    (hp : ∀ i : Fin N, p ≤ ‖(m.space i).starProjection (run q x i g)‖ ^ 2) :
    Real.sqrt N * Real.arcsin (Real.sqrt p) ≤ (2 * g.length + 1) * (Real.pi / 2) := by
  sorry

end Coelestis.QuantumInformation
