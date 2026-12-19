import ClassicalMechanics.Particles
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Spherical-wall virial pressure (MD-19)

Newtonian particles in a ball experience radial inward wall forces supported at wall contact.
Pressure is total radial load divided by sphere area. The virial of the wall forces is minus
three times volume times pressure. Newton's third law rewrites the internal force virial as
half a sum over ordered pairs. The imported bounded-virial averaging theorem then gives the
pressure relation in the long-time sense.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalDynamics

open ClassicalMechanics Matrix Filter
open scoped Topology

/-- The long-time virial pressure relation for radial wall loads in a ball. -/
theorem spherical_wall_virial_pressure {ι : Type*} [Fintype ι] (S : ParticleSystem ι)
    (R : ℝ) (hR : 0 < R) (load : ℝ → ι → ℝ)
    (hWall : ∀ t i, S.Fe t i = (-(load t i / R)) • S.x t i)
    (hContact : ∀ t i, load t i ≠ 0 → normSq (S.x t i) = R ^ 2)
    (ha : ∀ i, Continuous fun t => S.a t i)
    (hG : ∃ C : ℝ, ∀ t, |∑ i, S.m i * (S.x t i ⬝ᵥ S.v t i)| ≤ C) :
    let V := (4 / 3 : ℝ) * Real.pi * R ^ 3
    let P := fun t => (∑ i, load t i) / (4 * Real.pi * R ^ 2)
    Tendsto (fun τ : ℝ => τ⁻¹ * ∫ t in (0 : ℝ)..τ,
      (2 * S.kinetic t +
        (∑ i, ∑ j, (S.x t i - S.x t j) ⬝ᵥ S.F t i j) / 2 - 3 * V * P t)) atTop (𝓝 0) := by
  sorry

end Coelestis.ClassicalDynamics
