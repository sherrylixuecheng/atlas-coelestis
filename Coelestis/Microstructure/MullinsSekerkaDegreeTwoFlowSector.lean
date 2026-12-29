import Coelestis.Microstructure.MullinsSekerkaFiniteModeAdditivity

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
  constructor
  · exact (MvPolynomial.isHomogeneous_X_pow (R := ℝ) (0 : Fin 3) 2).sub
      (MvPolynomial.isHomogeneous_X_pow (R := ℝ) (1 : Fin 3) 2)
  · change laplacian mullinsSekerkaQuadrupolePolynomial = 0
    have hConstant (i : Fin 3) : MvPolynomial.pderiv i (2 : Poly3) = 0 := by
      simpa using (MvPolynomial.pderiv i).map_natCast 2
    simp [mullinsSekerkaQuadrupolePolynomial, laplacian, Fin.sum_univ_three,
      MvPolynomial.pderiv_X, hConstant]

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
  let σ := mullinsSekerkaModeGrowth 1 Δ Γ R M
  let Seed := mullinsSekerkaQuadrupolePolynomial
  let B := mullinsSekerkaQuadrupolePolynomialOrbit
  let L : Poly3 →ₗ[ℝ] L2S2Geom := continuousToLp.toLinearMap.comp restrictToSphere
  let I : sectorL2 2 →ₗ[ℝ] L2S2Geom := (sectorL2 2).subtype
  obtain ⟨seed, hSeed, hSpan, _⟩ := (mullinsSekerka_quadrupole_sector_bridge Δ Γ R M hR).2
  have hImage : sectorRotationOrbitSpan 2 seed ≤ (B.map L).comap I := by
    apply Submodule.span_le.mpr
    rintro _ ⟨ρ, rfl⟩
    change (sectorCompL2Rotation ρ 2 seed : L2S2Geom) ∈ B.map L
    have hOrbitPoly : Rotation.compPolynomial ρ.symm Seed ∈ B :=
      Submodule.subset_span ⟨ρ.symm, rfl⟩
    refine ⟨Rotation.compPolynomial ρ.symm Seed, hOrbitPoly, ?_⟩
    change continuousToLp (restrictToSphere (Rotation.compPolynomial ρ.symm Seed)) =
      Rotation.compL2Rotation ρ (seed : L2S2Geom)
    rw [hSeed, continuousToLp_compContinuous_symm, Rotation.restrictToSphere_compPolynomial]
  have hu : u ∈ sectorRotationOrbitSpan 2 seed := hSpan.symm ▸ Submodule.mem_top
  obtain ⟨P, hP, hRep⟩ := hImage hu
  change continuousToLp (restrictToSphere P) = (u : L2S2Geom) at hRep
  have hSector : B ≤ harmonicHomogeneousSubmodule 2 := by
    apply Submodule.span_le.mpr
    rintro _ ⟨ρ, rfl⟩
    exact ρ.compPolynomial_mem_harmonicHomogeneousSubmodule 2 mullinsSekerka_quadrupole_harmonicHomogeneous
  have hP2 : P ∈ harmonicHomogeneousSubmodule 2 := hSector hP
  refine ⟨P, hP, hP2, hRep, ?_, ?_, ?_⟩
  · intro P' hP' hRep'
    have hRestrict : restrictToSphere P' = restrictToSphere P :=
      ContinuousMap.toLp_injective rotationMeasure (hRep'.trans hRep.symm)
    have hpEq : (⟨P', hP'⟩ : harmonicHomogeneousSubmodule 2) = ⟨P, hP2⟩ :=
      restrictToSphere_injective_on_harmonicHomogeneousSubmodule 2 hRestrict
    exact congrArg Subtype.val hpEq
  · intro Q
    have hN : (northPole : E3) = WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ) := by
      change EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = _
      ext i
      fin_cases i <;> simp [EuclideanSpace.single]
    have hd := mullinsSekerka_sectoral_kernel_frame_deriv 1 Δ Γ R M Q P (by decide) hR
    apply hd.congr_deriv
    change MvPolynomial.eval (Q (WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ))).ofLp P * σ =
      σ * MvPolynomial.eval (Q (northPole : E3)).ofLp P
    rw [hN, mul_comm]
  · change continuousToLp (σ • restrictToSphere P) = σ • (u : L2S2Geom)
    rw [map_smul, hRep]

end Coelestis.Microstructure
