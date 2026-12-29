import Coelestis.Microstructure.MullinsSekerkaDegreeTwoFlowSector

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

private theorem sectoralRealCoefficients_eval (v : Fin 3 → ℝ) (p : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial.eval v (AddMonoidAlgebra.map Complex.reAddGroupHom p) =
      (MvPolynomial.eval (fun i => (v i : ℂ)) p).re := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
      simp only [AddMonoidAlgebra.map_add, map_add, Complex.add_re, hp, hq]
  | monomial d a =>
      have hm : AddMonoidAlgebra.map Complex.reAddGroupHom (MvPolynomial.monomial d a) =
          MvPolynomial.monomial d a.re := by
        exact AddMonoidAlgebra.map_single Complex.reAddGroupHom a d
      have hprod : (d.prod fun i n => (v i : ℂ) ^ n) = ((d.prod fun i n => v i ^ n : ℝ) : ℂ) := by
        simp [Finsupp.prod]
      rw [hm, MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
      change a.re * (d.prod fun i n => v i ^ n) =
        (a * (d.prod fun i n => (v i : ℂ) ^ n)).re
      rw [hprod]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private theorem sectoralRealCoefficients_pderiv (i : Fin 3) (p : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial.pderiv i (AddMonoidAlgebra.map Complex.reAddGroupHom p) =
      AddMonoidAlgebra.map Complex.reAddGroupHom (MvPolynomial.pderiv i p) := by
  ext d
  simp only [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_map, Finsupp.mapRange_apply,
    Complex.coe_reAddGroupHom]
  simp [Complex.mul_re]

/-- The vendor polynomial evaluates to the physical Cartesian seed. -/
theorem mullinsSekerka_sectoral_polynomial_eval (m : ℕ) (v : Fin 3 → ℝ) :
    MvPolynomial.eval v (mullinsSekerkaSectoralPolynomial m) =
      mullinsSekerkaSectoralCartesian m (v 0) (v 1) := by
  unfold mullinsSekerkaSectoralPolynomial mullinsSekerkaSectoralCartesian
  rw [sectoralRealCoefficients_eval]
  simp [mul_comm Complex.I]

/-- The sectoral seed is harmonic and homogeneous of the indicated degree. -/
theorem mullinsSekerka_sectoral_harmonicHomogeneous (m : ℕ) :
    mullinsSekerkaSectoralPolynomial m ∈ harmonicHomogeneousSubmodule (m + 1) := by
  let Z : MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1
  let q := Z ^ (m + 1)
  have hZ : Z.IsHomogeneous 1 := by
    exact (MvPolynomial.isHomogeneous_X ℂ 0).add
      (MvPolynomial.isHomogeneous_C_mul_X Complex.I 1)
  have hq : q.IsHomogeneous (m + 1) := by simpa only [q, one_mul] using hZ.pow (m + 1)
  refine ⟨?_, ?_⟩
  · change MvPolynomial.IsHomogeneous (AddMonoidAlgebra.map Complex.reAddGroupHom q) (m + 1)
    intro d hd
    apply hq
    intro hzero
    apply hd
    change (AddMonoidAlgebra.map Complex.reAddGroupHom q).coeff d = 0
    rw [AddMonoidAlgebra.coeff_map, Finsupp.mapRange_apply]
    change Complex.reAddGroupHom (q.coeff d) = 0
    rw [hzero, map_zero]
  · let D (i : Fin 3) : ℂ := if i = 0 then 1 else if i = 1 then Complex.I else 0
    have hD (i : Fin 3) : MvPolynomial.pderiv i Z = MvPolynomial.C (D i) := by
      fin_cases i <;> simp [Z, D, MvPolynomial.pderiv_X]
    have hNat (i : Fin 3) (k : ℕ) : MvPolynomial.pderiv i (k : MvPolynomial (Fin 3) ℂ) = 0 :=
      (MvPolynomial.pderiv i).map_natCast k
    have hDD (i : Fin 3) : MvPolynomial.pderiv i (MvPolynomial.pderiv i q) =
        ((m + 1 : ℕ) : MvPolynomial (Fin 3) ℂ) * (m : MvPolynomial (Fin 3) ℂ) *
          Z ^ (m - 1) * (MvPolynomial.C (D i) * MvPolynomial.C (D i)) := by
      rw [show MvPolynomial.pderiv i q =
          ((m + 1 : ℕ) : MvPolynomial (Fin 3) ℂ) * Z ^ m * MvPolynomial.C (D i) by
        simp only [q, MvPolynomial.pderiv_pow, Nat.add_sub_cancel_right, hD]]
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow]
      simp only [hNat, hD, MvPolynomial.pderiv_C, zero_mul, mul_zero, zero_add, add_zero]
      ring
    have hSum : (∑ i : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv i q)) = 0 := by
      simp only [Fin.sum_univ_three, hDD, D]
      norm_num [← map_mul, Complex.I_mul_I]
    change (∑ i : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv i
      (AddMonoidAlgebra.map Complex.reAddGroupHom q))) = 0
    simp_rw [sectoralRealCoefficients_pderiv]
    rw [← AddMonoidAlgebra.map_sum, hSum, AddMonoidAlgebra.map_zero]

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
  let σ := mullinsSekerkaModeGrowth m Δ Γ R M
  let Seed := mullinsSekerkaSectoralPolynomial m
  let B := mullinsSekerkaSectoralPolynomialOrbit m
  let L : Poly3 →ₗ[ℝ] L2S2Geom := continuousToLp.toLinearMap.comp restrictToSphere
  let I : sectorL2 (m + 1) →ₗ[ℝ] L2S2Geom := (sectorL2 (m + 1)).subtype
  have hSeed2 : Seed ∈ harmonicHomogeneousSubmodule (m + 1) := mullinsSekerka_sectoral_harmonicHomogeneous m
  let seed : sectorL2 (m + 1) :=
    ⟨continuousToLp (restrictToSphere Seed), continuousToLp_mem_sectorL2 (restrict_mem_sector hSeed2)⟩
  have hSeedNonzero : restrictToSphere Seed ≠ 0 := by
    let e₀ : S2 := ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by simp [PiLp.norm_single]⟩
    have hAt : restrictToSphere Seed e₀ = 1 := by
      rw [restrictToSphere_apply, mullinsSekerka_sectoral_polynomial_eval]
      simp [e₀, EuclideanSpace.single, mullinsSekerkaSectoralCartesian]
    intro h
    rw [h] at hAt
    norm_num at hAt
  have hSeed : (seed : L2S2Geom) = continuousToLp (restrictToSphere Seed) := rfl
  have hSeedL2 : seed ≠ 0 := by
    intro h
    have heq : continuousToLp (restrictToSphere Seed) = continuousToLp 0 := by
      simpa [seed] using congrArg (fun v : sectorL2 (m + 1) => (v : L2S2Geom)) h
    exact hSeedNonzero (ContinuousMap.toLp_injective rotationMeasure heq)
  have hSpan := sectorRotationOrbitSpan_eq_top_of_ne_zero hSeedL2
  have hImage : sectorRotationOrbitSpan (m + 1) seed ≤ (B.map L).comap I := by
    apply Submodule.span_le.mpr
    rintro _ ⟨ρ, rfl⟩
    change (sectorCompL2Rotation ρ (m + 1) seed : L2S2Geom) ∈ B.map L
    have hOrbitPoly : Rotation.compPolynomial ρ.symm Seed ∈ B :=
      Submodule.subset_span ⟨ρ.symm, rfl⟩
    refine ⟨Rotation.compPolynomial ρ.symm Seed, hOrbitPoly, ?_⟩
    change continuousToLp (restrictToSphere (Rotation.compPolynomial ρ.symm Seed)) =
      Rotation.compL2Rotation ρ (seed : L2S2Geom)
    rw [hSeed, continuousToLp_compContinuous_symm, Rotation.restrictToSphere_compPolynomial]
  have hu : u ∈ sectorRotationOrbitSpan (m + 1) seed := hSpan.symm ▸ Submodule.mem_top
  obtain ⟨P, hP, hRep⟩ := hImage hu
  change continuousToLp (restrictToSphere P) = (u : L2S2Geom) at hRep
  have hSector : B ≤ harmonicHomogeneousSubmodule (m + 1) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨ρ, rfl⟩
    exact ρ.compPolynomial_mem_harmonicHomogeneousSubmodule (m + 1) hSeed2
  have hP2 : P ∈ harmonicHomogeneousSubmodule (m + 1) := hSector hP
  refine ⟨P, hP, hP2, hRep, ?_, ?_, ?_⟩
  · intro P' hP' hRep'
    have hRestrict : restrictToSphere P' = restrictToSphere P :=
      ContinuousMap.toLp_injective rotationMeasure (hRep'.trans hRep.symm)
    have hpEq : (⟨P', hP'⟩ : harmonicHomogeneousSubmodule (m + 1)) = ⟨P, hP2⟩ :=
      restrictToSphere_injective_on_harmonicHomogeneousSubmodule (m + 1) hRestrict
    exact congrArg Subtype.val hpEq
  · intro Q
    have hN : (northPole : E3) = WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ) := by
      change EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = _
      ext i
      fin_cases i <;> simp [EuclideanSpace.single]
    have hd := mullinsSekerka_sectoral_kernel_frame_deriv m Δ Γ R M Q P hm hR
    apply hd.congr_deriv
    change MvPolynomial.eval (Q (WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ))).ofLp P * σ =
      σ * MvPolynomial.eval (Q (northPole : E3)).ofLp P
    rw [hN, mul_comm]
  · change continuousToLp (σ • restrictToSphere P) = σ • (u : L2S2Geom)
    rw [map_smul, hRep]

end Coelestis.Microstructure
