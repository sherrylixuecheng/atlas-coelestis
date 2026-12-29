import CoelestisStatements.NuclearPhysics.BohrWheelerSurfaceArea
import CoelestisStatements.NuclearPhysics.BohrWheelerCoulombEnergy

/-!
# NP-16 · Coulomb coefficient `−1/5` of the Bohr–Wheeler quadrupole deformation (statement)

NP-16 (`NuclearPhysics.BohrWheelerQuadrupole`) takes the quadratic energy change
`(2/5 E_S − 1/5 E_C) α²` of a liquid drop in one quadrupole mode as input.
`BohrWheelerSurfaceArea` derives the surface coefficient `2/5`; `BohrWheelerCoulombEnergy`
derives the reference self-energy `E_C = 16π²R₀⁵/15` (unit density). This statement is the
remaining Coulomb coefficient.

**Setting.** The deformed drop is the solid region bounded by the surface of
`BohrWheelerSurfaceArea`: in polar angle `θ` from the first coordinate axis,
`r < R(θ) = R₀ λ (1 + α P₂(cos θ))` (`quadrupoleDrop`, with `cos θ = x₁/|x|`). The scale
`λ = λ(α) > 0` keeps the volume `4πR₀³/3` for `|α| < 1/2` (incompressibility, hypothesis
`hVol`, the same as for the surface coefficient). The charge density is uniform; the Coulomb
energy is `coulombSelfEnergy` (unit density, Gaussian units), so any density `ρ` multiplies both
sides by `ρ²`.

**Statement.** `(E_C(α) − E_C(0))/α² → −(1/5) E_C(0)` as `α → 0`, i.e.
`E_C(α) = E_C (1 − (1/5) α² + o(α²))` (Bohr and Wheeler 1939, Eq. (9), quadrupole term).

**Not covered.** Higher multipoles, higher orders in `α`, finite-deformation saddle shapes,
diffuse surfaces and exchange corrections.

Catalogue: NP-16 (Coulomb half). Statement written by Claude Opus 5.5 medium; proof owed.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open MeasureTheory Set Real Filter
open scoped Topology

/-- The quadrupole-deformed liquid drop: the points with `|x| < R(θ)`, where
`R(θ) = R₀ λ (1 + α P₂(cos θ))` (`quadrupoleShape`) and `θ = arccos (x₁/|x|)` is the polar angle
from the first coordinate axis. -/
def quadrupoleDrop (R₀ scale α : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ‖x‖ < quadrupoleShape R₀ scale α (Real.arccos (x 0 / ‖x‖))}

noncomputable def sphereMeasure : Measure (EuclideanSpace ℝ (Fin 3)) :=
  (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.map Subtype.val

/-- **NP-16 Coulomb half.** For the incompressible quadrupole deformation of a uniformly
charged sphere of radius `R₀`, the Coulomb self-energy satisfies
`(E_C(α) − E_C)/α² → −(1/5) E_C` as `α → 0`. -/
theorem bohrWheeler_quadrupole_coulomb_coefficient (R₀ : ℝ) (hR₀ : 0 < R₀) (scale : ℝ → ℝ)
    (hVol : ∀ α, |α| < 1 / 2 → 0 < scale α ∧
      axisymmetricVolume (quadrupoleShape R₀ (scale α) α) = 4 * π / 3 * R₀ ^ 3) :
    Tendsto (fun α => (coulombSelfEnergy (quadrupoleDrop R₀ (scale α) α) -
        coulombSelfEnergy (Metric.ball 0 R₀)) / α ^ 2) (𝓝[≠] 0)
      (𝓝 (-(1 / 5) * coulombSelfEnergy (Metric.ball 0 R₀))) := by
  sorry

end Coelestis.NuclearPhysics
