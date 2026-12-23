import Coelestis.QuantumInformation.GroverBoundedError

/-! # QI-101 tests

A concrete one-label search problem on `ℂ` (the single label space is all of `ℂ`, start state
`1`, no queries) discharges every hypothesis of `grover_bounded_error_lower` with success
threshold `p = 1`; the bound is attained there (`π/2 ≤ π/2`). The `N = 4` specialisation of
the abstract statement is kept. -/

open Coelestis.QuantumInformation

open FQChem.Complexity.SearchOptimality

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (q m : Labels 4 E) {x : E} (hx : ‖x‖ = 1) (g : List (E ≃ₗᵢ[ℂ] E))
    (hp : ∀ i : Fin 4, 1 ≤ ‖(m.space i).starProjection (run q x i g)‖ ^ 2) :
    Real.sqrt 4 * (Real.pi / 2) ≤ (2 * g.length + 1) * (Real.pi / 2) := by
  simpa using grover_bounded_error_lower q m hx g hp

namespace CoelestisTest.QuantumInformation.GroverBoundedError

/-- One label whose marked subspace is the whole of `ℂ`. -/
private noncomputable def oneLabel : Labels 1 ℂ where
  space := fun _ => ⊤
  mass_le v := by simp [Submodule.starProjection_top]

private theorem oneLabel_success (i : Fin 1) :
    (1 : ℝ) ≤ ‖(oneLabel.space i).starProjection (run oneLabel (1 : ℂ) i [])‖ ^ 2 := by
  simp [oneLabel, run, Submodule.starProjection_top]

/-- Headline theorem with every hypothesis discharged (`N = 1`, `p = 1`, zero queries). -/
example :
    Real.sqrt ((1 : ℕ) : ℝ) * Real.arcsin (Real.sqrt 1) ≤
      (2 * (([] : List (ℂ ≃ₗᵢ[ℂ] ℂ)).length : ℝ) + 1) * (Real.pi / 2) :=
  grover_bounded_error_lower oneLabel oneLabel (by simp) [] oneLabel_success

/-- Known answer: both sides of that instance equal `π/2`. -/
example :
    Real.sqrt ((1 : ℕ) : ℝ) * Real.arcsin (Real.sqrt 1) =
      (2 * (([] : List (ℂ ≃ₗᵢ[ℂ] ℂ)).length : ℝ) + 1) * (Real.pi / 2) := by
  simp

/-- Known answer: the equal-prior success of the zero-query run is `1`. -/
example : averageSuccess oneLabel (fun i => run oneLabel (1 : ℂ) i []) = 1 := by
  simp [averageSuccess, oneLabel, run, Submodule.starProjection_top]

end CoelestisTest.QuantumInformation.GroverBoundedError
