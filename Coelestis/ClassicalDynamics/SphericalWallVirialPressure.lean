import ClassicalMechanics.Virial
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
  obtain ⟨C, hC⟩ := hG
  have wallVirial (t : ℝ) :
      (∑ i, S.x t i ⬝ᵥ S.Fe t i) = -R * ∑ i, load t i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : load t i = 0
    · simp [hWall, hi]
    · rw [hWall, dotProduct_smul, smul_eq_mul, ← normSq, hContact t i hi]
      field_simp
  have pairVirial (t : ℝ) :
      (∑ i, ∑ j, (S.x t i - S.x t j) ⬝ᵥ S.F t i j) =
        2 * ∑ i, ∑ j, S.x t i ⬝ᵥ S.F t i j := by
    have hSwap : (∑ i, ∑ j, S.x t j ⬝ᵥ S.F t i j) =
        -(∑ i, ∑ j, S.x t i ⬝ᵥ S.F t i j) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [S.reaction t i j, dotProduct_neg]
    simp only [sub_dotProduct, Finset.sum_sub_distrib]
    rw [hSwap]
    ring
  dsimp only
  convert S.virial ha hC using 3 with τ
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [pairVirial, ParticleSystem.virialF]
  simp only [dotProduct_add, dotProduct_sum, Finset.sum_add_distrib, wallVirial]
  have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp
  ring

end Coelestis.ClassicalDynamics
