import ClassicalMechanics.Virial
import ClassicalMechanics.Particles
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Virial pressure in a polyhedral container (MD-08)

Theory: finitely many Newtonian particles are confined by plane walls `f` with outward normals
`n f`, support numbers `h f` and areas `A f`. Wall forces act along the normals at contact.
The wall virial is minus the sum of `h f` times the load on wall `f`. For a polyhedron with the
origin inside, the volume is `(1/3) Σ h f A f`, so the pressure in the virial equation is the
average of the wall pressures weighted by `h f A f`.
Assumptions: continuous accelerations, bounded virial, normal wall loads supported at contact.
Results: the averaged relation for wall loads, and the pressure form for that weighted average.
Proof sketch: compute the wall and pair virials and apply the averaged virial theorem MD-08.1.
Not covered: impulsive hard walls, existence of separate time averages, the geometric formula
for the volume (its value is a hypothesis `hVolume`).
Catalogue id: MD-08. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false
namespace Coelestis.ClassicalDynamics

open ClassicalMechanics Matrix Filter
open scoped Topology

/-- Averaged virial relation with plane walls: each wall contributes support number times load. -/
theorem polyhedral_wall_virial {ι φ : Type*} [Fintype ι] [Fintype φ] (S : ParticleSystem ι)
    (n : φ → Vec) (h : φ → ℝ) (load : ℝ → ι → φ → ℝ)
    (hWall : ∀ t i, S.Fe t i = ∑ f, (-(load t i f)) • n f)
    (hContact : ∀ t i f, load t i f ≠ 0 → S.x t i ⬝ᵥ n f = h f)
    (ha : ∀ i, Continuous fun t => S.a t i)
    (hG : ∃ C : ℝ, ∀ t, |∑ i, S.m i * (S.x t i ⬝ᵥ S.v t i)| ≤ C) :
    Tendsto (fun τ : ℝ => τ⁻¹ * ∫ t in (0 : ℝ)..τ,
      (2 * S.kinetic t +
        (∑ i, ∑ j, (S.x t i - S.x t j) ⬝ᵥ S.F t i j) / 2 -
          ∑ f, h f * ∑ i, load t i f)) atTop (𝓝 0) := by
  sorry

/-- Pressure form: `3 V P` with `P` the average of the wall pressures weighted by `h f A f`. -/
theorem polyhedral_wall_virial_pressure {ι φ : Type*} [Fintype ι] [Fintype φ]
    (S : ParticleSystem ι) (n : φ → Vec) (h A : φ → ℝ) (V : ℝ) (load : ℝ → ι → φ → ℝ)
    (hVolumePos : 0 < V) (hVolume : 3 * V = ∑ f, h f * A f) (hArea : ∀ f, 0 < A f)
    (hWall : ∀ t i, S.Fe t i = ∑ f, (-(load t i f)) • n f)
    (hContact : ∀ t i f, load t i f ≠ 0 → S.x t i ⬝ᵥ n f = h f)
    (ha : ∀ i, Continuous fun t => S.a t i)
    (hG : ∃ C : ℝ, ∀ t, |∑ i, S.m i * (S.x t i ⬝ᵥ S.v t i)| ≤ C) :
    let P := fun t => (∑ f, h f * A f * ((∑ i, load t i f) / A f)) / ∑ f, h f * A f
    Tendsto (fun τ : ℝ => τ⁻¹ * ∫ t in (0 : ℝ)..τ,
      (2 * S.kinetic t +
        (∑ i, ∑ j, (S.x t i - S.x t j) ⬝ᵥ S.F t i j) / 2 - 3 * V * P t)) atTop (𝓝 0) := by
  sorry

end Coelestis.ClassicalDynamics
