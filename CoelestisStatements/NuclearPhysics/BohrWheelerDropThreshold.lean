import CoelestisStatements.NuclearPhysics.BohrWheelerCoulombCoefficient
import CoelestisStatements.NuclearPhysics.BohrWheelerEnergyThreshold

/-!
# NP-16 · Bohr–Wheeler threshold for the incompressible quadrupole drop

A drop of reference radius `R₀ > 0`, surface tension `σ > 0` and uniform unit charge density
(Gaussian units) follows the axisymmetric quadrupole family
`R₀ λ(α)(1 + α P₂(cos θ))`. The positive scale fixes the volume at `4πR₀³/3` for
`|α| < 1/2`. At zero amplitude the volume identity fixes `λ(0) = 1`. The undeformed
drop is therefore the open ball, with surface energy `4πR₀²σ` and Coulomb self-energy
`16π²R₀⁵/15`.

The Coulomb coefficient theorem identifies the Coulomb limit with this same spherical
reference energy. The geometric surface-energy threshold then gives the limit of the
total energy change divided by `α²` and its sign at every fissility. The strict signs
give strict energy changes for sufficiently small nonzero amplitudes. At unit fissility
the quadratic coefficient vanishes. Higher orders, other deformation modes and
finite-deformation barrier energies are outside the result.

Source: Bohr and Wheeler (1939), Eq. (9), catalogue reference `bohr1939mechanism`.
Catalogue NP-16. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open Real Filter
open scoped Topology

/-- The fixed-volume quadrupole drop has a spherical zero-amplitude reference and a
second-order total-energy threshold at unit fissility. -/
theorem bohrWheeler_quadrupole_drop_threshold (R₀ σ : ℝ) (hR₀ : 0 < R₀) (hσ : 0 < σ)
    (scale : ℝ → ℝ)
    (hVol : ∀ α, |α| < 1 / 2 → 0 < scale α ∧
      axisymmetricVolume (quadrupoleShape R₀ (scale α) α) = 4 * π / 3 * R₀ ^ 3) :
    let Es (α : ℝ) := σ * axisymmetricArea (quadrupoleShape R₀ (scale α) α)
    let Ec (α : ℝ) := coulombSelfEnergy (quadrupoleDrop R₀ (scale α) α)
    let coefficient := 2 / 5 * Es 0 - 1 / 5 * Ec 0
    let fissility := Ec 0 / (2 * Es 0)
    scale 0 = 1 ∧
    quadrupoleDrop R₀ (scale 0) 0 = Metric.ball 0 R₀ ∧
    Es 0 = 4 * π * R₀ ^ 2 * σ ∧
    Ec 0 = 16 * π ^ 2 / 15 * R₀ ^ 5 ∧
    Tendsto (fun α => (Es α + Ec α - (Es 0 + Ec 0)) / α ^ 2) (𝓝[≠] 0) (𝓝 coefficient) ∧
    (0 < coefficient ↔ fissility < 1) ∧
    (coefficient = 0 ↔ fissility = 1) ∧
    (coefficient < 0 ↔ 1 < fissility) ∧
    (fissility < 1 → ∀ᶠ α in 𝓝[≠] 0, Es 0 + Ec 0 < Es α + Ec α) ∧
    (1 < fissility → ∀ᶠ α in 𝓝[≠] 0, Es α + Ec α < Es 0 + Ec 0) := by
  sorry

end Coelestis.NuclearPhysics
