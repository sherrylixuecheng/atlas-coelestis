import Coelestis.QuantumFieldTheory.ScalarFieldMicrocausality

/-! The zero test field has zero causal pairing and admits a commuting algebraic witness. -/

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

example (m : ℝ) (g : TestField 3 ℂ) : scalarFieldCausalPairing m 0 g = 0 := by
  simp [scalarFieldCausalPairing]

example (m : ℝ) (g : TestField 3 ℂ) :
    let f : TestField 3 ℂ := 0
    let Φ : TestField 3 ℂ → ℂ := fun _ => 1
    Disjoint (tsupport (f : SpaceTime 3 → ℂ))
      ((causalRelation 3).causalHull (tsupport (g : SpaceTime 3 → ℂ))) ∧
    ⁅Φ f, Φ g⁆ = (Complex.I * scalarFieldCausalPairing m f g) • (1 : ℂ) := by
  simp [scalarFieldCausalPairing, Ring.lie_def]

end CoelestisTest.QuantumFieldTheory
