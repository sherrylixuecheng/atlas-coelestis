import Coelestis.NuclearPhysics.BohrWheelerQuadrupole
import Coelestis.NuclearPhysics.BohrWheelerSurfaceArea

/-!
# NP-16 · Bohr–Wheeler quadrupole threshold from the geometric surface energy

The host `NuclearPhysics.BohrWheelerQuadrupole` (NP-16.1) classifies the sign of
`(2/5 E_S − 1/5 E_C) α²`; both coefficients are written into its definition
`quadrupoleEnergyChange`. Here the energy change is the actual change of the liquid-drop
energy along an incompressible quadrupole family, and no coefficient sits in a definition.

Setting. A drop of radius `R₀ > 0` with surface tension `σ > 0` is deformed to
`R(θ) = R₀ λ(α)(1 + α P₂(cos θ))`, the scale `λ(α) > 0` fixing the volume at `4πR₀³/3`
(`hVol`, for `|α| < 1/2`). Its surface energy is `σ A(α)`, where `A` is the area of the
axially symmetric surface (`axisymmetricArea`); the spherical value is `E_S = 4πR₀²σ`.
The Coulomb self-energy along the same family is a function `E_C(α)` with spherical value
`E_C(0)`.

Derived: the surface half. `(σA(α) − E_S)/α² → (2/5)E_S` is
`bohrWheeler_quadrupole_surface_energy` (module `BohrWheelerSurfaceArea`).

Still assumed (`hCoulomb`): the fixed-volume second-order Coulomb coefficient of a uniformly
charged drop, `(E_C(α) − E_C(0))/α² → −(1/5)E_C(0)`. It is an explicit hypothesis on the
Coulomb energy, not part of a definition.

Result (`bohrWheeler_quadrupole_threshold_of_surface_area`). The total energy change
`ΔE(α) = (σA(α) + E_C(α)) − (E_S + E_C(0))` satisfies `ΔE(α)/α² → 2/5 E_S − 1/5 E_C(0)`;
this limit is positive, zero or negative exactly when the fissility `x = E_C(0)/(2E_S)` is
below, at or above `1` (via the host theorem `bohr_wheeler_quadrupole_threshold` at unit
amplitude). For `x < 1` every small nonzero deformation raises the energy; for `x > 1` every
small nonzero deformation lowers it. At `x = 1` the second-order term vanishes and nothing
is claimed.

Not covered: the derivation of the Coulomb coefficient `−1/5` (self-energy integral of the
deformed uniformly charged drop), higher multipoles, higher orders, saddle shapes, shell
corrections and fission dynamics.

Catalogue: NP-16 (proposed NP-16.3; the surface coefficient is proposed as NP-16.2).
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open Real Filter
open scoped Topology

/-- **NP-16 threshold with derived surface term.** For the incompressible quadrupole family of
a drop with surface tension `σ > 0`, geometric surface energy `σ A(α)` and a Coulomb energy
`E_C(α)` whose fixed-volume second-order coefficient is `−(1/5)E_C(0)`, the energy change
`ΔE(α)` satisfies `ΔE(α)/α² → 2/5 E_S − 1/5 E_C(0)` with `E_S = 4πR₀²σ`. The limit is
positive, zero or negative exactly for fissility `E_C(0)/(2E_S)` below, at or above `1`;
below `1` small nonzero deformations raise the energy, above `1` they lower it. -/
theorem bohrWheeler_quadrupole_threshold_of_surface_area (R₀ σ : ℝ) (hR₀ : 0 < R₀)
    (hσ : 0 < σ) (scale : ℝ → ℝ)
    (hVol : ∀ α, |α| < 1 / 2 → 0 < scale α ∧
      axisymmetricVolume (quadrupoleShape R₀ (scale α) α) = 4 * π / 3 * R₀ ^ 3)
    (coulombEnergy : ℝ → ℝ)
    (hCoulomb : Tendsto (fun α => (coulombEnergy α - coulombEnergy 0) / α ^ 2) (𝓝[≠] 0)
      (𝓝 (-(1 / 5) * coulombEnergy 0))) :
    Tendsto (fun α => (σ * axisymmetricArea (quadrupoleShape R₀ (scale α) α) +
        coulombEnergy α - (4 * π * R₀ ^ 2 * σ + coulombEnergy 0)) / α ^ 2) (𝓝[≠] 0)
      (𝓝 (2 / 5 * (4 * π * R₀ ^ 2 * σ) - 1 / 5 * coulombEnergy 0)) ∧
    (0 < 2 / 5 * (4 * π * R₀ ^ 2 * σ) - 1 / 5 * coulombEnergy 0 ↔
      coulombEnergy 0 / (2 * (4 * π * R₀ ^ 2 * σ)) < 1) ∧
    (2 / 5 * (4 * π * R₀ ^ 2 * σ) - 1 / 5 * coulombEnergy 0 = 0 ↔
      coulombEnergy 0 / (2 * (4 * π * R₀ ^ 2 * σ)) = 1) ∧
    (2 / 5 * (4 * π * R₀ ^ 2 * σ) - 1 / 5 * coulombEnergy 0 < 0 ↔
      1 < coulombEnergy 0 / (2 * (4 * π * R₀ ^ 2 * σ))) ∧
    (coulombEnergy 0 / (2 * (4 * π * R₀ ^ 2 * σ)) < 1 →
      ∀ᶠ α in 𝓝[≠] 0, 4 * π * R₀ ^ 2 * σ + coulombEnergy 0 <
        σ * axisymmetricArea (quadrupoleShape R₀ (scale α) α) + coulombEnergy α) ∧
    (1 < coulombEnergy 0 / (2 * (4 * π * R₀ ^ 2 * σ)) →
      ∀ᶠ α in 𝓝[≠] 0, σ * axisymmetricArea (quadrupoleShape R₀ (scale α) α) +
        coulombEnergy α < 4 * π * R₀ ^ 2 * σ + coulombEnergy 0) := by
  have hSurface := bohrWheeler_quadrupole_surface_energy R₀ σ hR₀ scale hVol
  have hES : 0 < 4 * π * R₀ ^ 2 * σ := by positivity
  -- the second-order coefficient of the total energy
  have hLimit : Tendsto (fun α => (σ * axisymmetricArea (quadrupoleShape R₀ (scale α) α) +
        coulombEnergy α - (4 * π * R₀ ^ 2 * σ + coulombEnergy 0)) / α ^ 2) (𝓝[≠] 0)
      (𝓝 (2 / 5 * (4 * π * R₀ ^ 2 * σ) - 1 / 5 * coulombEnergy 0)) := by
    have hSum := hSurface.add hCoulomb
    rw [show 2 / 5 * (4 * π * R₀ ^ 2 * σ) + -(1 / 5) * coulombEnergy 0 =
      2 / 5 * (4 * π * R₀ ^ 2 * σ) - 1 / 5 * coulombEnergy 0 by ring] at hSum
    refine hSum.congr fun α => ?_
    ring
  -- the sign classification, from the host theorem at unit amplitude
  obtain ⟨hPos, hZero, hNeg⟩ :=
    bohr_wheeler_quadrupole_threshold (coulomb := coulombEnergy 0) hES (one_ne_zero (α := ℝ))
  have hHost : quadrupoleEnergyChange (4 * π * R₀ ^ 2 * σ) (coulombEnergy 0) 1 =
      2 / 5 * (4 * π * R₀ ^ 2 * σ) - 1 / 5 * coulombEnergy 0 := by
    unfold quadrupoleEnergyChange
    ring
  rw [hHost] at hPos hZero hNeg
  refine ⟨hLimit, hPos, hZero, hNeg, fun hBelow => ?_, fun hAbove => ?_⟩
  · filter_upwards [hLimit.eventually (lt_mem_nhds (hPos.mpr hBelow)), self_mem_nhdsWithin]
      with α hRatio hNonzero
    have hα : α ≠ 0 := hNonzero
    have hSq : 0 < α ^ 2 := sq_pos_of_ne_zero hα
    have hProd := mul_pos hRatio hSq
    rw [div_mul_cancel₀ _ hSq.ne'] at hProd
    linarith
  · filter_upwards [hLimit.eventually (gt_mem_nhds (hNeg.mpr hAbove)), self_mem_nhdsWithin]
      with α hRatio hNonzero
    have hα : α ≠ 0 := hNonzero
    have hSq : 0 < α ^ 2 := sq_pos_of_ne_zero hα
    have hProd := mul_neg_of_neg_of_pos hRatio hSq
    rw [div_mul_cancel₀ _ hSq.ne'] at hProd
    linarith

end Coelestis.NuclearPhysics
