import CoelestisStatements.Microstructure.MullinsSekerkaDegreeTwoFlowSector

/-!
# MK-12 · Physical flow on each fixed harmonic shape sector

The one-sided quasistatic sectoral seed for Mullins and Sekerka
(1963), `mullins1963morphological`, doi:10.1063/1.1702607, is the real
coefficient part of the ambient polynomial `(X₀ + i X₁)^(m+1)`.
Its algebraic Laplacian vanishes and evaluation at the first
coordinate axis is one. Therefore its orthogonal orbit spans the
entire fixed-degree sector of the admitted Apache-2.0
`gleason-theorem-lean` library, pinned to upstream commit
`6d574e041bcde06c43b7010caa56bbb87f8cb342`.

Each sector vector has a finite carried-polynomial representative.
The physical first-order chart velocity of the corresponding
finite superposition defines a continuous response whose `L²` class
is precisely the degree exponent times the sector vector. This
construction is fixed-degree and uses a frozen reference sphere.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open SphericalHarmonics
open scoped MeasureTheory BigOperators

namespace Coelestis.Microstructure

/-- The real sectoral harmonic polynomial in the vendor coefficient ring. -/
noncomputable def mullinsSekerkaSectoralPolynomial (m : ℕ) : Poly3 :=
  AddMonoidAlgebra.map Complex.reAddGroupHom
    (((MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ) +
      MvPolynomial.C Complex.I * MvPolynomial.X (1 : Fin 3)) ^ (m + 1))

/-- The finite ambient polynomial orbit of the sectoral seed. -/
noncomputable def mullinsSekerkaSectoralPolynomialOrbit (m : ℕ) : Submodule ℝ Poly3 :=
  Submodule.span ℝ (Set.range fun ρ : Rotation => ρ.compPolynomial (mullinsSekerkaSectoralPolynomial m))

/-- The vendor polynomial evaluates to the physical Cartesian seed. -/
theorem mullinsSekerka_sectoral_polynomial_eval (m : ℕ) (v : Fin 3 → ℝ) :
    MvPolynomial.eval v (mullinsSekerkaSectoralPolynomial m) =
      mullinsSekerkaSectoralCartesian m (v 0) (v 1) := by
  sorry

/-- The sectoral seed is harmonic and homogeneous of the indicated degree. -/
theorem mullinsSekerka_sectoral_harmonicHomogeneous (m : ℕ) :
    mullinsSekerkaSectoralPolynomial m ∈ harmonicHomogeneousSubmodule (m + 1) := by
  sorry

/-- The actual frozen-radius velocity response factors through every fixed
shape-degree sector, independently of the finite carried representation. -/
theorem mullinsSekerka_harmonic_sector_actual_flow (m : ℕ) (Δ Γ R M : ℝ) (hm : 0 < m)
    (hR : 0 < R) (u : sectorL2 (m + 1)) :
    let σ := mullinsSekerkaModeGrowth m Δ Γ R M
    ∃ P : Poly3,
      P ∈ mullinsSekerkaSectoralPolynomialOrbit m ∧
      P ∈ harmonicHomogeneousSubmodule (m + 1) ∧
      continuousToLp (restrictToSphere P) = (u : L2S2Geom) ∧
      (∀ P' : Poly3, P' ∈ harmonicHomogeneousSubmodule (m + 1) →
        continuousToLp (restrictToSphere P') = (u : L2S2Geom) → P' = P) ∧
      (∀ Q : Rotation, HasDerivAt
        (mullinsSekerkaSectoralKernelFrameVelocity m Δ Γ R M Q P)
        ((σ • restrictToSphere P) (Q.toSphere northPole)) 0) ∧
      continuousToLp (σ • restrictToSphere P) = ((σ • u : sectorL2 (m + 1)) : L2S2Geom) := by
  sorry

end Coelestis.Microstructure
