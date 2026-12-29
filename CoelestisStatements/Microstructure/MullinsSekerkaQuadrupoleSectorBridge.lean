import CoelestisStatements.Microstructure.MullinsSekerkaSectoralSphereVelocity
import SphericalHarmonics.NorthFixedSectorDimension
import SphericalHarmonics.CyclicSchur

/-!
# MK-12 · Finite harmonic-sector bridge for the physical quadrupole

The physical quadrupole of the one-sided quasistatic model of Mullins
and Sekerka (1963), `mullins1963morphological`, doi:10.1063/1.1702607,
is the restriction of `X₀² - X₁²`. This polynomial is a nonzero member
of the actual degree-two harmonic sector of the vendored
`gleason-theorem-lean` library (markkasaurus, Apache-2.0, upstream
commit `6d574e041bcde06c43b7010caa56bbb87f8cb342`).

The actual physical first variation on the sectoral witness agrees
pointwise with the mode exponent times this restriction. Its orbit
under the vendor's orthogonal action `Rotation` spans the degree-two
sector, so that any linear extension equivariant for that action is
uniquely fixed by this response.
The physical covariance and the operator domain for an infinite
harmonic sum are separate questions.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open SphericalHarmonics
open scoped MeasureTheory

namespace Coelestis.Microstructure

/-- The degree-two ambient polynomial corresponding to the physical
sectoral quadrupole. -/
noncomputable def mullinsSekerkaQuadrupolePolynomial : Poly3 :=
  MvPolynomial.X (0 : Fin 3) ^ 2 - MvPolynomial.X (1 : Fin 3) ^ 2

/-- The physical quadrupole realizes a cyclic witness in the actual
degree-two harmonic sector. Its measured multiplier determines every
rotation-equivariant linear extension on that sector. -/
theorem mullinsSekerka_quadrupole_sector_bridge (Δ Γ R M : ℝ) (hR : 0 < R) :
    let P := mullinsSekerkaQuadrupolePolynomial
    let σ := mullinsSekerkaModeGrowth 1 Δ Γ R M
    (∀ (a b : ℝ), 0 ≤ 1 - a ^ 2 →
      deriv (mullinsSekerkaSectoralSphereNormalVelocity 1 Δ Γ R M a b) 0 =
        σ * MvPolynomial.eval
          (fun i : Fin 3 => (![Real.sqrt (1 - a ^ 2) * Real.cos b,
            Real.sqrt (1 - a ^ 2) * Real.sin b, a] : Fin 3 → ℝ) i) P) ∧
    ∃ u : sectorL2 2,
      (u : L2S2Geom) = continuousToLp (restrictToSphere P) ∧
      sectorRotationOrbitSpan 2 u = ⊤ ∧
      ∀ T : sectorL2 2 →L[ℝ] sectorL2 2,
        SectorEndomorphism.IsRotationEquivariant T → T u = σ • u →
        T = SectorEndomorphism.scalarId 2 σ := by
  sorry

end Coelestis.Microstructure
