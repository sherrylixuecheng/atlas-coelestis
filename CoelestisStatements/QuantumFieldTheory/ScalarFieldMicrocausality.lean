import PhyslibAlpha.ClassicalFieldTheory.KleinGordon.Solution
import Mathlib.Algebra.Lie.OfAssociative

/-!
# QF-66 · Microcausality of smeared scalar fields satisfying the Klein–Gordon CCR

On Minkowski spacetime let the causal propagator be the retarded solution minus
the advanced solution. For two smooth compactly supported complex test fields,
causal support makes the bilinear propagator pairing vanish when the supports
are causally disjoint. In a complex algebra, the smeared fields therefore commute
if their commutator is i times this pairing times the unit. The CCR is a hypothesis.
-/

namespace Coelestis.QuantumFieldTheory

open Minkowski CausalRelation MeasureTheory KleinGordon.Solution

/-- Bilinear smearing of the Klein–Gordon causal propagator against two test fields. -/
noncomputable def scalarFieldCausalPairing {d : ℕ} (m : ℝ) (f g : TestField d ℂ) : ℂ :=
  ∫ x : SpaceTime d, (f : SpaceTime d → ℂ) x *
    (propagator ℂ m g : SpaceTime d → ℂ) x

/-- The causal propagator has zero pairing for causally disjoint test supports. -/
theorem scalarFieldCausalPairing_eq_zero {d : ℕ} (m : ℝ) (f g : TestField d ℂ)
    (hSpacelike : Disjoint (tsupport (f : SpaceTime d → ℂ))
      ((causalRelation d).causalHull (tsupport (g : SpaceTime d → ℂ)))) :
    scalarFieldCausalPairing m f g = 0 := by
  unfold scalarFieldCausalPairing
  have hPointwise (x : SpaceTime d) :
      (f : SpaceTime d → ℂ) x * (propagator ℂ m g : SpaceTime d → ℂ) x = 0 := by
    by_cases hx : x ∈ tsupport (f : SpaceTime d → ℂ)
    · exact mul_eq_zero.mpr (Or.inr (image_eq_zero_of_notMem_tsupport fun h =>
        Set.disjoint_left.mp hSpacelike hx (propagator_support g h)))
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  simp only [hPointwise, integral_zero]

/-- The Klein–Gordon commutator relation implies spacelike commutation. -/
theorem scalarField_commute_of_spacelike {d : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (m : ℝ) (Φ : TestField d ℂ → A) (f g : TestField d ℂ)
    (hCCR : ⁅Φ f, Φ g⁆ = (Complex.I * scalarFieldCausalPairing m f g) • (1 : A))
    (hSpacelike : Disjoint (tsupport (f : SpaceTime d → ℂ))
      ((causalRelation d).causalHull (tsupport (g : SpaceTime d → ℂ)))) :
    Commute (Φ f) (Φ g) := by
  have hZero := scalarFieldCausalPairing_eq_zero m f g hSpacelike
  rwa [hZero, mul_zero, zero_smul, Ring.lie_def, sub_eq_zero] at hCCR

end Coelestis.QuantumFieldTheory
