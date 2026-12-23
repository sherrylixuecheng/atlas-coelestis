import Coelestis.QuantumFieldTheory.ScalarFieldMicrocausality

/-!
# Checks of scalar-field microcausality (QF-66)

The pairing integrand is integrable for any two test fields. Known answer: the zero
test field has zero causal pairing. Non-vacuity: the zero field has empty support,
so it is causally disjoint from every test field `g`; both theorems are applied to
this pair in `d = 3`, `m = 1`, with the scalar CCR witness `Φ = 1` in `ℂ`.
A witness with two nonzero, causally separated bump fields is not constructed here.
-/

set_option autoImplicit false

namespace CoelestisTest.QuantumFieldTheory

open Coelestis.QuantumFieldTheory
open Minkowski CausalRelation MeasureTheory KleinGordon.Solution

example {d : ℕ} (m : ℝ) (f g : TestField d ℂ) :
    Integrable (fun x : SpaceTime d => (f : SpaceTime d → ℂ) x *
      (propagator ℂ m g : SpaceTime d → ℂ) x) := by
  have hCont := (smoothFields_contDiff f.val).continuous.mul
    (smoothFields_contDiff (propagator ℂ m g)).continuous
  have hCompact : HasCompactSupport (f : SpaceTime d → ℂ) := f.property
  exact hCont.integrable_of_hasCompactSupport hCompact.mul_right

/-- Known answer: the zero field pairs to zero. -/
example (g : TestField 3 ℂ) : scalarFieldCausalPairing 1 0 g = 0 := by
  simp [scalarFieldCausalPairing]

private theorem zero_spacelike (g : TestField 3 ℂ) :
    Disjoint (tsupport ((0 : TestField 3 ℂ) : SpaceTime 3 → ℂ))
      ((causalRelation 3).causalHull (tsupport (g : SpaceTime 3 → ℂ))) := by
  simp

/-- The vanishing theorem applied to the causally disjoint pair `(0, g)`. -/
example (g : TestField 3 ℂ) : scalarFieldCausalPairing 1 0 g = 0 :=
  scalarFieldCausalPairing_eq_zero 1 0 g (zero_spacelike g)

/-- The commutation theorem applied with the scalar CCR witness `Φ = 1`. -/
example (g : TestField 3 ℂ) : Commute ((fun _ : TestField 3 ℂ => (1 : ℂ)) 0)
    ((fun _ : TestField 3 ℂ => (1 : ℂ)) g) :=
  scalarField_commute_of_spacelike 1 (fun _ => (1 : ℂ)) 0 g
    (by simp [scalarFieldCausalPairing, Ring.lie_def]) (zero_spacelike g)

end CoelestisTest.QuantumFieldTheory
