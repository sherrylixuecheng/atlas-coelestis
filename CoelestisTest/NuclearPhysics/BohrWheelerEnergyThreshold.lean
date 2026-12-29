import Coelestis.NuclearPhysics.BohrWheelerEnergyThreshold
import CoelestisTest.NuclearPhysics.BohrWheelerSurfaceArea

/-!
# Tests for NP-16 · Threshold with the geometric surface energy

* Known answer: the derived limit `2/5 E_S − 1/5 E_C(0)` is the host's
  `quadrupoleEnergyChange E_S E_C(0) 1`, and the fissility is the host's `liquidDropFissility`.
* Witness: `R₀ = σ = 1`, the volume-preserving scale `volumeScale` of the surface-area tests and
  the Coulomb family `E_C(α) = E₀(1 − α²/5)` satisfy all hypotheses together. With `E₀ = 4π`
  (fissility `1/2`) the theorem yields stability of every small nonzero deformation; with
  `E₀ = 16π` (fissility `2`) instability.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics.BohrWheelerEnergyThresholdTest

open Real Filter Coelestis.NuclearPhysics Coelestis.NuclearPhysics.BohrWheelerSurfaceAreaTest
open scoped Topology

/-- The derived coefficient agrees with the host definition at unit amplitude. -/
example (ES EC : ℝ) : quadrupoleEnergyChange ES EC 1 = 2 / 5 * ES - 1 / 5 * EC := by
  unfold quadrupoleEnergyChange; ring

example (ES EC : ℝ) : liquidDropFissility ES EC = EC / (2 * ES) := rfl

/-- A Coulomb family with second-order coefficient `−E₀/5`. -/
noncomputable def coulombWitness (E₀ α : ℝ) : ℝ := E₀ * (1 - α ^ 2 / 5)

theorem coulombWitness_coefficient (E₀ : ℝ) :
    Tendsto (fun α => (coulombWitness E₀ α - coulombWitness E₀ 0) / α ^ 2) (𝓝[≠] 0)
      (𝓝 (-(1 / 5) * coulombWitness E₀ 0)) := by
  have hConst : Tendsto (fun _ : ℝ => -(1 / 5) * coulombWitness E₀ 0) (𝓝[≠] 0)
      (𝓝 (-(1 / 5) * coulombWitness E₀ 0)) := tendsto_const_nhds
  refine hConst.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hNonzero
  have hα : α ≠ 0 := hNonzero
  unfold coulombWitness
  field_simp
  ring

/-- Fissility `1/2`: every small nonzero incompressible deformation raises the energy. -/
example : ∀ᶠ α in 𝓝[≠] 0, 4 * π * 1 ^ 2 * 1 + coulombWitness (4 * π) 0 <
    1 * axisymmetricArea (quadrupoleShape 1 (volumeScale α) α) +
      coulombWitness (4 * π) α := by
  have h := bohrWheeler_quadrupole_threshold_of_surface_area 1 1 one_pos one_pos volumeScale
    (fun α hα => volumeScale_spec 1 α hα) (coulombWitness (4 * π))
    (coulombWitness_coefficient (4 * π))
  refine h.2.2.2.2.1 ?_
  have hpi : 0 < π := pi_pos
  rw [div_lt_one (by positivity)]
  unfold coulombWitness
  nlinarith

/-- Fissility `2`: every small nonzero incompressible deformation lowers the energy. -/
example : ∀ᶠ α in 𝓝[≠] 0, 1 * axisymmetricArea (quadrupoleShape 1 (volumeScale α) α) +
      coulombWitness (16 * π) α < 4 * π * 1 ^ 2 * 1 + coulombWitness (16 * π) 0 := by
  have h := bohrWheeler_quadrupole_threshold_of_surface_area 1 1 one_pos one_pos volumeScale
    (fun α hα => volumeScale_spec 1 α hα) (coulombWitness (16 * π))
    (coulombWitness_coefficient (16 * π))
  refine h.2.2.2.2.2 ?_
  have hpi : 0 < π := pi_pos
  rw [one_lt_div (by positivity)]
  unfold coulombWitness
  nlinarith

end Coelestis.NuclearPhysics.BohrWheelerEnergyThresholdTest
