import Coelestis.SolidState.FriedelLaw

/-! Tests for `Coelestis.SolidState.FriedelLaw`. -/

set_option autoImplicit false

namespace CoelestisTest.SolidState

open Complex Coelestis.SolidState
open scoped ComplexConjugate

/-- Known answer: a single scatterer at the origin has `F(h) = f(h)`. -/
example (f : ℝ → ℂ) (h : ℝ) :
    formStructureFactor (fun _ : Fin 1 => f) (fun _ => (0 : ℝ)) h = f h := by
  simp [formStructureFactor]

/-- Non-vacuity: two real, constant (hence even) form factors at arbitrary positions satisfy the
hypotheses of Friedel's law. -/
example (r : Fin 2 → ℝ) (h : ℝ) :
    ‖formStructureFactor (fun (j : Fin 2) (_ : ℝ) => (((j : ℕ) : ℂ) + 1)) r (-h)‖ ^ 2 =
      ‖formStructureFactor (fun (j : Fin 2) (_ : ℝ) => (((j : ℕ) : ℂ) + 1)) r h‖ ^ 2 :=
  friedel_intensity _ r h (fun j => by simp) (fun _ => rfl)

/-- The anomalous counterexample is available. -/
example : ∃ (f : Fin 2 → ℝ → ℂ) (r : Fin 2 → ℝ) (h : ℝ), (∀ j, f j (-h) = f j h) ∧
    ‖formStructureFactor f r (-h)‖ ≠ ‖formStructureFactor f r h‖ :=
  friedel_fails_of_complex

end CoelestisTest.SolidState
