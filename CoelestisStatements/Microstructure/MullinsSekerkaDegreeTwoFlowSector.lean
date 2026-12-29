import CoelestisStatements.Microstructure.MullinsSekerkaFiniteModeAdditivity

/-!
# MK-12 · Physical flow on the full degree-two harmonic sector

Use the vendor's finite orbit span of the nonzero quadrupole to lift
each degree-two vector to a finite sum of carried quadrupole
polynomials. The lift is unique among harmonic homogeneous
polynomials because restriction and the map into the vendor's
`L²(S²)` are injective there.

The originating one-sided model is Mullins and Sekerka (1963),
`mullins1963morphological`, doi:10.1063/1.1702607. We evaluate the
actual finite assembled exterior velocity in each radial chart.
Its first variation is a continuous polynomial restriction, and its
`L²` class is the actual sector vector multiplied by the degree-two
exponent. The sector representation and orthogonal action come from
Apache-2.0 `gleason-theorem-lean`, pinned to upstream commit
`6d574e041bcde06c43b7010caa56bbb87f8cb342`.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open SphericalHarmonics
open scoped MeasureTheory

namespace Coelestis.Microstructure

/-- Finite linear combinations of carried quadrupole polynomials. -/
noncomputable def mullinsSekerkaQuadrupolePolynomialOrbit : Submodule ℝ Poly3 :=
  Submodule.span ℝ (Set.range fun ρ : Rotation => ρ.compPolynomial mullinsSekerkaQuadrupolePolynomial)

/-- The physical quadrupole seed is harmonic homogeneous of degree two. -/
theorem mullinsSekerka_quadrupole_harmonicHomogeneous :
    mullinsSekerkaQuadrupolePolynomial ∈ harmonicHomogeneousSubmodule 2 := by
  sorry

/-- Each degree-two sector vector has a finite, canonical harmonic
polynomial representative. Its actual first-order chart response
factors through the degree-two `L²` class. -/
theorem mullinsSekerka_degree_two_sector_actual_flow (Δ Γ R M : ℝ) (hR : 0 < R)
    (u : sectorL2 2) :
    let σ := mullinsSekerkaModeGrowth 1 Δ Γ R M
    ∃ P : Poly3,
      P ∈ mullinsSekerkaQuadrupolePolynomialOrbit ∧
      P ∈ harmonicHomogeneousSubmodule 2 ∧
      continuousToLp (restrictToSphere P) = (u : L2S2Geom) ∧
      (∀ P' : Poly3, P' ∈ harmonicHomogeneousSubmodule 2 →
        continuousToLp (restrictToSphere P') = (u : L2S2Geom) → P' = P) ∧
      (∀ Q : Rotation, HasDerivAt
        (mullinsSekerkaSectoralKernelFrameVelocity 1 Δ Γ R M Q P)
        ((σ • restrictToSphere P) (Q.toSphere northPole)) 0) ∧
      continuousToLp (σ • restrictToSphere P) = ((σ • u : sectorL2 2) : L2S2Geom) := by
  sorry

end Coelestis.Microstructure
