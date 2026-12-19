import Coelestis.AMOPhysics.FanoDrivenResponse

set_option autoImplicit false
open scoped BigOperators
open Coelestis.AMOPhysics

/-- A transition drives a genuinely coupled channel even when d vanishes. -/
example : fanoDrivenVertex (ι := Unit) (fun _ => 0) (fun _ => 1) (fun _ => 1) 1 0 = 1 := by
  simp [fanoDrivenVertex]

/-- The general driven system has a solution for this upper-half-plane
parameter, with a nonzero channel coupling and nonzero channel source. -/
example : ∃ (a : ℂ) (b : Unit → ℂ),
    Complex.I * a - ∑ j : Unit, (starRingEnd ℂ (1 : ℂ)) * b j = 0 ∧
    ∀ j, Complex.I * b j = a + 1 := by
  let E : Unit → ℝ := fun _ => 0
  let g : Unit → ℂ := fun _ => 1
  let a := fanoDrivenVertex E g g Complex.I 0 /
    (Complex.I - (0 : ℝ) - fanoChannelShift E g Complex.I)
  let b : Unit → ℂ := fun j => (g j * a + g j) / (Complex.I - E j)
  have h := (fano_driven_channel_solution E g g 0 Complex.I 0 a b (by simp)).mpr
    ⟨rfl, fun _ => rfl⟩
  exact ⟨a, b, by simpa [E, g] using h⟩
