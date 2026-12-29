import Coelestis.Microstructure.MullinsSekerkaHarmonicFlowSector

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
  obtain ⟨P, hOrbit, hP, hRep, hUnique, hFlow, _⟩ :=
    mullinsSekerka_harmonic_sector_actual_flow m Δ Γ R M hm hR u
  constructor
  · rintro ⟨hu, P', _, hP', hRep', hFlow'⟩
    have hEq := hUnique P' hP' hRep'
    subst P'
    have hRestrict : restrictToSphere P ≠ 0 := by
      intro hZero
      apply hu
      apply Subtype.ext
      change (u : L2S2Geom) = 0
      simpa only [hZero, map_zero] using hRep.symm
    obtain ⟨x, hx⟩ := exists_point_ne_zero_of_ne_zero hRestrict
    obtain ⟨ρ, hρ⟩ := exists_rotation_toSphereEquiv_eq_northPole x
    have hFrame : Rotation.toSphere ρ.symm northPole = x := by
      change ρ.toSphereEquiv.symm northPole = x
      rw [← hρ]
      exact ρ.toSphereEquiv.left_inv x
    have hSlope := (hFlow' ρ.symm).unique (hFlow ρ.symm)
    rw [hFrame] at hSlope
    change rate * restrictToSphere P x =
      mullinsSekerkaModeGrowth m Δ Γ R M * restrictToSphere P x at hSlope
    exact ⟨hu, (mul_left_inj' hx).mp hSlope⟩
  · rintro ⟨hu, rfl⟩
    exact ⟨hu, P, hOrbit, hP, hRep, hFlow⟩

/-- At least one actual nonzero shape eigenmode grows precisely above
the quadrupole radius. At equality degree two is marginal and every
higher-degree physical eigenmode decays. -/
theorem mullinsSekerka_physical_harmonic_instability
    (Δ Γ R M : ℝ) (hΔ : 0 < Δ) (hΓ : 0 ≤ Γ) (hR : 0 < R) (hM : 0 < M) :
    let E := fun m rate => ∃ u : sectorL2 (m + 1), mullinsSekerkaPhysicalSectorEigenmode m Δ Γ R M u rate
    ((∃ m > 0, ∃ rate > 0, E m rate) ↔ 14 * Γ / Δ < R) ∧
    ((∃ rate > 0, E 1 rate) ↔ 14 * Γ / Δ < R) ∧
    (R = 14 * Γ / Δ → E 1 0 ∧ ∀ m > 1, ∀ rate, E m rate → rate < 0) := by
  let E := fun m rate => ∃ u : sectorL2 (m + 1), mullinsSekerkaPhysicalSectorEigenmode m Δ Γ R M u rate
  let d := fun m => deriv (mullinsSekerkaMovingExteriorVelocity R M (mullinsSekerkaSectoral m)
      (mullinsSekerkaSectoralExteriorField m Δ Γ R)) 0
  have hE (m : ℕ) (hm : 0 < m) (rate : ℝ) : E m rate ↔ rate = d m := by
    have hD : d m = mullinsSekerkaModeGrowth m Δ Γ R M :=
      (mullinsSekerka_sectoral_exterior_velocity_deriv m Δ Γ R M hm hR).deriv
    rw [hD]
    constructor
    · rintro ⟨u, hMode⟩
      exact ((mullinsSekerka_physical_sector_eigenmode_iff m Δ Γ R M hm hR u rate).mp hMode).2
    · intro hLam
      let P := mullinsSekerkaSectoralPolynomial m
      have hP : P ∈ harmonicHomogeneousSubmodule (m + 1) :=
        mullinsSekerka_sectoral_harmonicHomogeneous m
      let u : sectorL2 (m + 1) :=
        ⟨continuousToLp (restrictToSphere P), continuousToLp_mem_sectorL2 (restrict_mem_sector hP)⟩
      have hu : u ≠ 0 := by
        intro hZero
        have hLp : continuousToLp (restrictToSphere P) = continuousToLp 0 := by
          simpa [u] using congrArg (fun v : sectorL2 (m + 1) => (v : L2S2Geom)) hZero
        have hRest := ContinuousMap.toLp_injective rotationMeasure hLp
        let e₀ : S2 := ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by simp [PiLp.norm_single]⟩
        have hAt : restrictToSphere P e₀ = 1 := by
          rw [restrictToSphere_apply, mullinsSekerka_sectoral_polynomial_eval]
          simp [e₀, EuclideanSpace.single, mullinsSekerkaSectoralCartesian]
        rw [hRest] at hAt
        norm_num at hAt
      exact ⟨u, (mullinsSekerka_physical_sector_eigenmode_iff m Δ Γ R M hm hR u rate).mpr ⟨hu, hLam⟩⟩
  have hGrowth (m : ℕ) (hm : 0 < m) : (∃ rate > 0, E m rate) ↔ 0 < d m := by
    constructor
    · rintro ⟨rate, hRate, hMode⟩
      rwa [← (hE m hm rate).mp hMode]
    · intro hd
      exact ⟨d m, hd, (hE m hm (d m)).mpr rfl⟩
  obtain ⟨_, hGlobal, hQuad, hCritical⟩ :=
    mullinsSekerka_sectoral_exterior_instability_threshold Δ Γ R M hΔ hΓ hR hM
  change ((∃ m > 0, ∃ rate > 0, E m rate) ↔ _) ∧ ((∃ rate > 0, E 1 rate) ↔ _) ∧
    (_ → E 1 0 ∧ ∀ m > 1, ∀ rate, E m rate → rate < 0)
  refine ⟨?_, (hGrowth 1 (by decide)).trans hQuad, ?_⟩
  · constructor
    · rintro ⟨m, hm, hg⟩
      exact hGlobal.mp ⟨m, hm, (hGrowth m hm).mp hg⟩
    · intro hRadius
      obtain ⟨m, hm, hd⟩ := hGlobal.mpr hRadius
      exact ⟨m, hm, (hGrowth m hm).mpr hd⟩
  · intro hRadius
    obtain ⟨hZero, hDecay⟩ := hCritical hRadius
    refine ⟨(hE 1 (by decide) 0).mpr hZero.symm, ?_⟩
    intro m hm rate hMode
    rw [(hE m (by omega) rate).mp hMode]
    exact hDecay m hm

end Coelestis.Microstructure
