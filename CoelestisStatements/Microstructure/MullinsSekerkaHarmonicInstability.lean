import CoelestisStatements.Microstructure.MullinsSekerkaHarmonicFlowSector

/-!
# MK-12 · First instability across harmonic shape degrees

In the one-sided quasistatic Mullins–Sekerka model (1963),
`mullins1963morphological`, doi:10.1063/1.1702607, an eigenmode is a nonzero
sphere-sector vector whose actual first-order exterior chart velocity
is a scalar multiple of its polynomial height in every frame.
Uniqueness of the polynomial lift and of the pointwise derivative
identifies that scalar. A normalized sectoral seed supplies a nonzero
vector in each degree. For positive driving, radius and mobility, and
nonnegative capillarity, growth therefore starts at the sharp degree-two
radius. Degree two is the only marginal shape degree at that radius.

The calculation applies to fixed reference radius and harmonic sectors
of degree at least two. It does not address superpositions across
different degrees, time-dependent radii, or nonlinear stability.
The sphere sectors are from Apache-2.0 `gleason-theorem-lean`, pinned
to upstream commit `6d574e041bcde06c43b7010caa56bbb87f8cb342`.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open SphericalHarmonics

namespace Coelestis.Microstructure

/-- The continuous representative of a nonzero harmonic shape has the
indicated first-order normal velocity in every physical radial chart. -/
def mullinsSekerkaPhysicalSectorEigenmode (m : ℕ) (Δ Γ R M : ℝ)
    (u : sectorL2 (m + 1)) (rate : ℝ) : Prop :=
  u ≠ 0 ∧ ∃ P : Poly3,
    P ∈ mullinsSekerkaSectoralPolynomialOrbit m ∧
    P ∈ harmonicHomogeneousSubmodule (m + 1) ∧
    continuousToLp (restrictToSphere P) = (u : L2S2Geom) ∧
    ∀ Q : Rotation, HasDerivAt
      (mullinsSekerkaSectoralKernelFrameVelocity m Δ Γ R M Q P)
      ((rate • restrictToSphere P) (Q.toSphere northPole)) 0

/-- A nonzero vector is a physical eigenmode exactly at its degree exponent. -/
theorem mullinsSekerka_physical_sector_eigenmode_iff (m : ℕ) (Δ Γ R M : ℝ)
    (hm : 0 < m) (hR : 0 < R) (u : sectorL2 (m + 1)) (rate : ℝ) :
    mullinsSekerkaPhysicalSectorEigenmode m Δ Γ R M u rate ↔
      u ≠ 0 ∧ rate = mullinsSekerkaModeGrowth m Δ Γ R M := by
  sorry

/-- At least one actual nonzero shape eigenmode grows precisely above
the quadrupole radius. At equality degree two is marginal and every
higher-degree physical eigenmode decays. -/
theorem mullinsSekerka_physical_harmonic_instability
    (Δ Γ R M : ℝ) (hΔ : 0 < Δ) (hΓ : 0 ≤ Γ) (hR : 0 < R) (hM : 0 < M) :
    let E := fun m rate => ∃ u : sectorL2 (m + 1), mullinsSekerkaPhysicalSectorEigenmode m Δ Γ R M u rate
    ((∃ m > 0, ∃ rate > 0, E m rate) ↔ 14 * Γ / Δ < R) ∧
    ((∃ rate > 0, E 1 rate) ↔ 14 * Γ / Δ < R) ∧
    (R = 14 * Γ / Δ → E 1 0 ∧ ∀ m > 1, ∀ rate, E m rate → rate < 0) := by
  sorry

end Coelestis.Microstructure
