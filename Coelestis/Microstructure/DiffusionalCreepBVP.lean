import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# MK-18 and MK-19 · Diffusional creep from a steady vacancy boundary-value problem

**Theory.** In Nabarro–Herring and Coble creep, vacancies diffuse from grain faces under
tension to faces under compression. A normal stress `σ` on a face changes the equilibrium
vacancy concentration there by the Boltzmann factor `exp(± σ Ω / k T)`. Solving the steady
diffusion problem between the faces gives the vacancy flux, and the flux, converted to a
strain rate, gives the linear creep laws `ε̇ ∝ σ Ω D / (k T d²)` (Herring 1950, lattice
diffusion) and `ε̇ ∝ σ Ω δ D_gb / (k T d³)` (Coble 1963, grain-boundary diffusion).

**Setting.** One-dimensional diffusion path `[0, d]` with `d > 0`. The vacancy concentration
`c : ℝ → ℝ` is differentiable with differentiable derivative (it is taken to be twice
differentiable on all of `ℝ`, i.e. it extends smoothly past the path ends), satisfies the steady
diffusion equation without sources, `c'' = 0` on `(0, d)`, and the Dirichlet boundary values
`c 0 = c₀ exp(σ Ω / k T)` (tensile face, a vacancy source) and `c d = c₀ exp(-σ Ω / k T)`
(compressive face, a vacancy sink). The Fick flux is `J = - D_v c'`.

**What is derived.**
* `steady_profile_eq_linear`, `steady_profile_deriv`, `steady_profile_unique`,
  `linear_profile_solves`: the boundary-value problem has exactly one solution on `[0, d]`, the
  linear profile (two applications of the mean value theorem).
* `steady_vacancy_flux`: the Fick flux is the same at every point of the path and equals
  `D_v c₀ (exp(σΩ/kT) - exp(-σΩ/kT)) / d = (2 D_v c₀ / d) sinh(σΩ/kT)`.
* `steady_vacancy_flux_ge_linear`, `steady_vacancy_flux_linear_response`: for `σ ≥ 0` the flux
  is at least its linearization `2 D_v c₀ σ Ω / (k T d)`, and `J / σ → 2 D_v c₀ Ω / (k T d)` as
  `σ → 0`.
* `nabarro_herring_strain_rate`: with the strain-rate model `ε̇ = J Ω / d` and the lattice
  self-diffusivity `D = D_v c₀ Ω`, `ε̇ = (2 D / d²) sinh(σΩ/kT)`, `ε̇ ≥ 2 σ Ω D / (k T d²)` for
  `σ ≥ 0`, and `ε̇ / σ → 2 Ω D / (k T d²)` as `σ → 0`.
* `coble_strain_rate`: the same profile along a grain-boundary path of width `δ` whose flux
  passes through the cross-section fraction `δ / d`, `ε̇ = (δ / d) J_gb Ω / d`, with
  `D_gb = D_gb,v c₀ Ω`, gives `ε̇ = (2 δ D_gb / d³) sinh(σΩ/kT)` and the linear law
  `ε̇ / σ → 2 Ω δ D_gb / (k T d³)`.

**Explicit model inputs.** The stress-dependent boundary concentrations, the strain-rate
conversions `ε̇ = J Ω / d` (each vacancy carried across a grain of size `d` transfers volume
`Ω`) and `ε̇ = (δ / d) J_gb Ω / d`, and the diffusivity identifications `D = D_v c₀ Ω`,
`D_gb = D_gb,v c₀ Ω` are hypotheses. The numerical prefactor `2` is the one of this
one-dimensional geometry; Herring's and Coble's prefactors for equiaxed three-dimensional grains
are not derived.

**Not covered.** Three-dimensional grain geometry and its prefactors, the derivation of the
Boltzmann boundary condition from the vacancy chemical potential, interface-reaction control,
grain-boundary sliding accommodation, and transient (non-steady) diffusion.

Catalogue ids: MK-18, MK-19. Statement and proof written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Topology Set

namespace Coelestis.Microstructure

/-- First mean-value step: `c'' = 0` on `(0, d)` makes `c'` constant on `[0, d]`. -/
private lemma deriv_eq_deriv_zero {c : ℝ → ℝ} {d : ℝ}
    (hDiff2 : Differentiable ℝ (deriv c))
    (hSteady : ∀ x ∈ Ioo 0 d, deriv (deriv c) x = 0) :
    ∀ x ∈ Icc 0 d, deriv c x = deriv c 0 := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with hZero | hPos
  · rw [← hZero]
  · obtain ⟨ξ, hξ, hSlope⟩ := exists_deriv_eq_slope (deriv c) hPos
      hDiff2.continuous.continuousOn hDiff2.differentiableOn
    rw [hSteady ξ ⟨hξ.1, lt_of_lt_of_le hξ.2 hx.2⟩, eq_comm, div_eq_zero_iff] at hSlope
    rcases hSlope with hEq | hEq
    · linarith
    · linarith

/-- Second mean-value step: `c` is affine on `[0, d]` with slope `c' 0`. -/
private lemma eq_affine {c : ℝ → ℝ} {d : ℝ}
    (hDiff : Differentiable ℝ c) (hDiff2 : Differentiable ℝ (deriv c))
    (hSteady : ∀ x ∈ Ioo 0 d, deriv (deriv c) x = 0) :
    ∀ x ∈ Icc 0 d, c x = c 0 + deriv c 0 * x := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with hZero | hPos
  · rw [← hZero]; ring
  · obtain ⟨ξ, hξ, hSlope⟩ := exists_deriv_eq_slope c hPos
      hDiff.continuous.continuousOn hDiff.differentiableOn
    have hConst := deriv_eq_deriv_zero hDiff2 hSteady ξ
      ⟨hξ.1.le, (lt_of_lt_of_le hξ.2 hx.2).le⟩
    rw [hConst, sub_zero, eq_div_iff hPos.ne'] at hSlope
    linarith

/-- The steady, source-free vacancy profile with end values `a` and `b` is the linear
interpolation `a + (b - a) x / d` on the whole path. -/
theorem steady_profile_eq_linear (c : ℝ → ℝ) (d a b : ℝ) (hd : 0 < d)
    (hDiff : Differentiable ℝ c) (hDiff2 : Differentiable ℝ (deriv c))
    (hSteady : ∀ x ∈ Ioo 0 d, deriv (deriv c) x = 0)
    (hLeft : c 0 = a) (hRight : c d = b) :
    ∀ x ∈ Icc 0 d, c x = a + (b - a) / d * x := by
  have hAff := eq_affine hDiff hDiff2 hSteady
  have hEnd := hAff d ⟨hd.le, le_rfl⟩
  have hSlope : deriv c 0 = (b - a) / d := by
    rw [eq_div_iff hd.ne']; rw [hLeft, hRight] at hEnd; linarith
  intro x hx
  rw [hAff x hx, hLeft, hSlope]

/-- The derivative of the steady profile is the constant `(b - a) / d` on the whole path. -/
theorem steady_profile_deriv (c : ℝ → ℝ) (d a b : ℝ) (hd : 0 < d)
    (hDiff : Differentiable ℝ c) (hDiff2 : Differentiable ℝ (deriv c))
    (hSteady : ∀ x ∈ Ioo 0 d, deriv (deriv c) x = 0)
    (hLeft : c 0 = a) (hRight : c d = b) :
    ∀ x ∈ Icc 0 d, deriv c x = (b - a) / d := by
  have hEnd := eq_affine hDiff hDiff2 hSteady d ⟨hd.le, le_rfl⟩
  intro x hx
  rw [deriv_eq_deriv_zero hDiff2 hSteady x hx, eq_div_iff hd.ne']
  rw [hLeft, hRight] at hEnd
  linarith

/-- Uniqueness: two solutions of the same steady boundary-value problem agree on `[0, d]`. -/
theorem steady_profile_unique (c₁ c₂ : ℝ → ℝ) (d a b : ℝ) (hd : 0 < d)
    (hDiff₁ : Differentiable ℝ c₁) (hDiff2₁ : Differentiable ℝ (deriv c₁))
    (hSteady₁ : ∀ x ∈ Ioo 0 d, deriv (deriv c₁) x = 0)
    (hLeft₁ : c₁ 0 = a) (hRight₁ : c₁ d = b)
    (hDiff₂ : Differentiable ℝ c₂) (hDiff2₂ : Differentiable ℝ (deriv c₂))
    (hSteady₂ : ∀ x ∈ Ioo 0 d, deriv (deriv c₂) x = 0)
    (hLeft₂ : c₂ 0 = a) (hRight₂ : c₂ d = b) :
    ∀ x ∈ Icc 0 d, c₁ x = c₂ x := by
  intro x hx
  rw [steady_profile_eq_linear c₁ d a b hd hDiff₁ hDiff2₁ hSteady₁ hLeft₁ hRight₁ x hx,
    steady_profile_eq_linear c₂ d a b hd hDiff₂ hDiff2₂ hSteady₂ hLeft₂ hRight₂ x hx]

/-- Existence: the linear profile satisfies every hypothesis of the boundary-value problem. -/
theorem linear_profile_solves (d a b : ℝ) (hd : 0 < d) :
    Differentiable ℝ (fun x : ℝ => a + (b - a) / d * x) ∧
      Differentiable ℝ (deriv (fun x : ℝ => a + (b - a) / d * x)) ∧
      (∀ x ∈ Ioo 0 d, deriv (deriv (fun x : ℝ => a + (b - a) / d * x)) x = 0) ∧
      (a + (b - a) / d * 0 = a) ∧ (a + (b - a) / d * d = b) := by
  have hDeriv : deriv (fun x : ℝ => a + (b - a) / d * x) = fun _ => (b - a) / d := by
    funext x
    have hHas : HasDerivAt (fun x : ℝ => a + (b - a) / d * x) ((b - a) / d) x := by
      simpa using ((hasDerivAt_id x).const_mul ((b - a) / d)).const_add a
    exact hHas.deriv
  refine ⟨?_, ?_, ?_, by ring, ?_⟩
  · fun_prop
  · rw [hDeriv]; fun_prop
  · intro x _; rw [hDeriv]; simp
  · field_simp; ring

/-- Fick flux of the steady vacancy profile: the same at every point of the path, equal to
`D_v c₀ (exp(σΩ/kT) - exp(-σΩ/kT)) / d`, i.e. `(2 D_v c₀ / d) sinh(σΩ/kT)`. -/
theorem steady_vacancy_flux (c : ℝ → ℝ) (d Dv c₀ σ Ω kT : ℝ) (hd : 0 < d)
    (hDiff : Differentiable ℝ c) (hDiff2 : Differentiable ℝ (deriv c))
    (hSteady : ∀ x ∈ Ioo 0 d, deriv (deriv c) x = 0)
    (hTensile : c 0 = c₀ * Real.exp (σ * Ω / kT))
    (hCompressive : c d = c₀ * Real.exp (-(σ * Ω / kT))) :
    ∀ x ∈ Icc 0 d,
      -Dv * deriv c x = Dv * c₀ * (Real.exp (σ * Ω / kT) - Real.exp (-(σ * Ω / kT))) / d ∧
      -Dv * deriv c x = 2 * Dv * c₀ / d * Real.sinh (σ * Ω / kT) := by
  intro x hx
  rw [steady_profile_deriv c d _ _ hd hDiff hDiff2 hSteady hTensile hCompressive x hx,
    Real.sinh_eq]
  constructor <;> ring

/-- Linear lower bound: for nonnegative stress the steady flux is at least its
small-stress linearization `2 D_v c₀ σ Ω / (k T d)` (from `sinh y ≥ y` for `y ≥ 0`). -/
theorem steady_vacancy_flux_ge_linear (c : ℝ → ℝ) (d Dv c₀ σ Ω kT : ℝ) (hd : 0 < d)
    (hDv : 0 ≤ Dv) (hc₀ : 0 ≤ c₀) (hσ : 0 ≤ σ) (hΩ : 0 ≤ Ω) (hkT : 0 < kT)
    (hDiff : Differentiable ℝ c) (hDiff2 : Differentiable ℝ (deriv c))
    (hSteady : ∀ x ∈ Ioo 0 d, deriv (deriv c) x = 0)
    (hTensile : c 0 = c₀ * Real.exp (σ * Ω / kT))
    (hCompressive : c d = c₀ * Real.exp (-(σ * Ω / kT))) :
    ∀ x ∈ Icc 0 d, 2 * Dv * c₀ * σ * Ω / (kT * d) ≤ -Dv * deriv c x := by
  intro x hx
  rw [(steady_vacancy_flux c d Dv c₀ σ Ω kT hd hDiff hDiff2 hSteady hTensile
    hCompressive x hx).2]
  have hArg : 0 ≤ σ * Ω / kT := div_nonneg (mul_nonneg hσ hΩ) hkT.le
  have hSinh : σ * Ω / kT ≤ Real.sinh (σ * Ω / kT) := Real.self_le_sinh_iff.mpr hArg
  have hCoef : 0 ≤ 2 * Dv * c₀ / d := by positivity
  calc 2 * Dv * c₀ * σ * Ω / (kT * d) = 2 * Dv * c₀ / d * (σ * Ω / kT) := by
        field_simp
    _ ≤ 2 * Dv * c₀ / d * Real.sinh (σ * Ω / kT) := mul_le_mul_of_nonneg_left hSinh hCoef

/-- `A sinh(σ a) / σ → A a` as `σ → 0`: the derivative of `sinh` at `0` is `1`. -/
private lemma sinh_slope_tendsto (A a : ℝ) :
    Tendsto (fun σ : ℝ => A * Real.sinh (σ * a) / σ) (𝓝[≠] 0) (𝓝 (A * a)) := by
  have hHas : HasDerivAt (fun σ : ℝ => A * Real.sinh (σ * a)) (A * a) 0 := by
    have hInner : HasDerivAt (fun σ : ℝ => σ * a) a 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const a
    have hComp := ((Real.hasDerivAt_sinh _).comp (0 : ℝ) hInner).const_mul A
    simpa using hComp
  have hTend := hasDerivAt_iff_tendsto_slope.mp hHas
  refine hTend.congr' (Eventually.of_forall fun σ => ?_)
  simp [slope_def_field, div_eq_inv_mul]

/-- Linear response of the steady vacancy flux: for a family of steady profiles indexed by the
stress, `J(σ) / σ → 2 D_v c₀ Ω / (k T d)` as `σ → 0`. -/
theorem steady_vacancy_flux_linear_response (c : ℝ → ℝ → ℝ) (d Dv c₀ Ω kT x₀ : ℝ)
    (hd : 0 < d) (hkT : 0 < kT) (hx₀ : x₀ ∈ Icc 0 d)
    (hDiff : ∀ σ, Differentiable ℝ (c σ)) (hDiff2 : ∀ σ, Differentiable ℝ (deriv (c σ)))
    (hSteady : ∀ σ, ∀ x ∈ Ioo 0 d, deriv (deriv (c σ)) x = 0)
    (hTensile : ∀ σ, c σ 0 = c₀ * Real.exp (σ * Ω / kT))
    (hCompressive : ∀ σ, c σ d = c₀ * Real.exp (-(σ * Ω / kT))) :
    Tendsto (fun σ => -Dv * deriv (c σ) x₀ / σ) (𝓝[≠] 0)
      (𝓝 (2 * Dv * c₀ * Ω / (kT * d))) := by
  have hEq : ∀ σ, -Dv * deriv (c σ) x₀ / σ =
      2 * Dv * c₀ / d * Real.sinh (σ * (Ω / kT)) / σ := by
    intro σ
    rw [(steady_vacancy_flux (c σ) d Dv c₀ σ Ω kT hd (hDiff σ) (hDiff2 σ) (hSteady σ)
      (hTensile σ) (hCompressive σ) x₀ hx₀).2, mul_div_assoc σ]
  have hLim : 2 * Dv * c₀ * Ω / (kT * d) = 2 * Dv * c₀ / d * (Ω / kT) := by
    field_simp
  rw [hLim]
  exact (sinh_slope_tendsto _ _).congr (fun σ => (hEq σ).symm)

/-- **Nabarro–Herring creep.** Lattice vacancies diffuse across a grain of size `d`. With the
strain-rate model `ε̇ = J Ω / d` and the lattice self-diffusivity `D = D_v c₀ Ω`, the steady
boundary-value problem gives `ε̇ = (2 D / d²) sinh(σΩ/kT)`, the linear-stress bound
`ε̇ ≥ 2 σ Ω D / (k T d²)` for `σ ≥ 0`, and the small-stress law
`ε̇ / σ → 2 Ω D / (k T d²)`. -/
theorem nabarro_herring_strain_rate (c : ℝ → ℝ → ℝ) (strainRate : ℝ → ℝ)
    (d Dv c₀ Ω kT D x₀ : ℝ)
    (hd : 0 < d) (hDv : 0 ≤ Dv) (hc₀ : 0 ≤ c₀) (hΩ : 0 < Ω) (hkT : 0 < kT)
    (hx₀ : x₀ ∈ Icc 0 d)
    (hDiff : ∀ σ, Differentiable ℝ (c σ)) (hDiff2 : ∀ σ, Differentiable ℝ (deriv (c σ)))
    (hSteady : ∀ σ, ∀ x ∈ Ioo 0 d, deriv (deriv (c σ)) x = 0)
    (hTensile : ∀ σ, c σ 0 = c₀ * Real.exp (σ * Ω / kT))
    (hCompressive : ∀ σ, c σ d = c₀ * Real.exp (-(σ * Ω / kT)))
    (hStrain : ∀ σ, strainRate σ = (-Dv * deriv (c σ) x₀) * Ω / d)
    (hDiffusivity : D = Dv * c₀ * Ω) :
    (∀ σ, strainRate σ = 2 * D / d ^ 2 * Real.sinh (σ * Ω / kT)) ∧
      (∀ σ, 0 ≤ σ → 2 * σ * Ω * D / (kT * d ^ 2) ≤ strainRate σ) ∧
      Tendsto (fun σ => strainRate σ / σ) (𝓝[≠] 0) (𝓝 (2 * Ω * D / (kT * d ^ 2))) := by
  subst hDiffusivity
  have hFlux := fun σ => steady_vacancy_flux (c σ) d Dv c₀ σ Ω kT hd (hDiff σ) (hDiff2 σ)
    (hSteady σ) (hTensile σ) (hCompressive σ) x₀ hx₀
  have hClosed : ∀ σ, strainRate σ = 2 * (Dv * c₀ * Ω) / d ^ 2 * Real.sinh (σ * Ω / kT) := by
    intro σ
    rw [hStrain σ, (hFlux σ).2]
    field_simp
  refine ⟨hClosed, ?_, ?_⟩
  · intro σ hσ
    have hBound := steady_vacancy_flux_ge_linear (c σ) d Dv c₀ σ Ω kT hd hDv hc₀ hσ hΩ.le hkT
      (hDiff σ) (hDiff2 σ) (hSteady σ) (hTensile σ) (hCompressive σ) x₀ hx₀
    rw [hStrain σ]
    have hScale : 0 ≤ Ω / d := div_nonneg hΩ.le hd.le
    calc 2 * σ * Ω * (Dv * c₀ * Ω) / (kT * d ^ 2)
        = 2 * Dv * c₀ * σ * Ω / (kT * d) * (Ω / d) := by field_simp
      _ ≤ (-Dv * deriv (c σ) x₀) * (Ω / d) := mul_le_mul_of_nonneg_right hBound hScale
      _ = (-Dv * deriv (c σ) x₀) * Ω / d := by ring
  · have hResp := steady_vacancy_flux_linear_response c d Dv c₀ Ω kT x₀ hd hkT hx₀ hDiff hDiff2
      hSteady hTensile hCompressive
    have hMul := hResp.mul_const (Ω / d)
    have hLim : 2 * Dv * c₀ * Ω / (kT * d) * (Ω / d) = 2 * Ω * (Dv * c₀ * Ω) / (kT * d ^ 2) := by
      field_simp
    rw [hLim] at hMul
    refine hMul.congr (fun σ => ?_)
    rw [hStrain σ]
    ring

/-- **Coble creep.** The same steady vacancy profile along a grain-boundary path of width `δ`.
With the strain-rate model `ε̇ = (δ / d) J_gb Ω / d` (the boundary flux passes through the
cross-section fraction `δ / d`) and `D_gb = D_gb,v c₀ Ω`, the steady boundary-value problem
gives `ε̇ = (2 δ D_gb / d³) sinh(σΩ/kT)`, the bound `ε̇ ≥ 2 σ Ω δ D_gb / (k T d³)` for `σ ≥ 0`,
and the small-stress law `ε̇ / σ → 2 Ω δ D_gb / (k T d³)`. -/
theorem coble_strain_rate (c : ℝ → ℝ → ℝ) (strainRate : ℝ → ℝ)
    (d δ Dgbv c₀ Ω kT Dgb x₀ : ℝ)
    (hd : 0 < d) (hδ : 0 ≤ δ) (hDgbv : 0 ≤ Dgbv) (hc₀ : 0 ≤ c₀) (hΩ : 0 < Ω) (hkT : 0 < kT)
    (hx₀ : x₀ ∈ Icc 0 d)
    (hDiff : ∀ σ, Differentiable ℝ (c σ)) (hDiff2 : ∀ σ, Differentiable ℝ (deriv (c σ)))
    (hSteady : ∀ σ, ∀ x ∈ Ioo 0 d, deriv (deriv (c σ)) x = 0)
    (hTensile : ∀ σ, c σ 0 = c₀ * Real.exp (σ * Ω / kT))
    (hCompressive : ∀ σ, c σ d = c₀ * Real.exp (-(σ * Ω / kT)))
    (hStrain : ∀ σ, strainRate σ = δ / d * (-Dgbv * deriv (c σ) x₀) * Ω / d)
    (hDiffusivity : Dgb = Dgbv * c₀ * Ω) :
    (∀ σ, strainRate σ = 2 * δ * Dgb / d ^ 3 * Real.sinh (σ * Ω / kT)) ∧
      (∀ σ, 0 ≤ σ → 2 * σ * Ω * δ * Dgb / (kT * d ^ 3) ≤ strainRate σ) ∧
      Tendsto (fun σ => strainRate σ / σ) (𝓝[≠] 0) (𝓝 (2 * Ω * δ * Dgb / (kT * d ^ 3))) := by
  subst hDiffusivity
  have hFlux := fun σ => steady_vacancy_flux (c σ) d Dgbv c₀ σ Ω kT hd (hDiff σ) (hDiff2 σ)
    (hSteady σ) (hTensile σ) (hCompressive σ) x₀ hx₀
  have hClosed : ∀ σ,
      strainRate σ = 2 * δ * (Dgbv * c₀ * Ω) / d ^ 3 * Real.sinh (σ * Ω / kT) := by
    intro σ
    rw [hStrain σ, (hFlux σ).2]
    field_simp
  refine ⟨hClosed, ?_, ?_⟩
  · intro σ hσ
    have hBound := steady_vacancy_flux_ge_linear (c σ) d Dgbv c₀ σ Ω kT hd hDgbv hc₀ hσ hΩ.le
      hkT (hDiff σ) (hDiff2 σ) (hSteady σ) (hTensile σ) (hCompressive σ) x₀ hx₀
    rw [hStrain σ]
    have hScale : 0 ≤ δ * Ω / d ^ 2 := by positivity
    calc 2 * σ * Ω * δ * (Dgbv * c₀ * Ω) / (kT * d ^ 3)
        = 2 * Dgbv * c₀ * σ * Ω / (kT * d) * (δ * Ω / d ^ 2) := by field_simp
      _ ≤ (-Dgbv * deriv (c σ) x₀) * (δ * Ω / d ^ 2) :=
          mul_le_mul_of_nonneg_right hBound hScale
      _ = δ / d * (-Dgbv * deriv (c σ) x₀) * Ω / d := by field_simp
  · have hResp := steady_vacancy_flux_linear_response c d Dgbv c₀ Ω kT x₀ hd hkT hx₀ hDiff
      hDiff2 hSteady hTensile hCompressive
    have hMul := hResp.mul_const (δ * Ω / d ^ 2)
    have hLim : 2 * Dgbv * c₀ * Ω / (kT * d) * (δ * Ω / d ^ 2) =
        2 * Ω * δ * (Dgbv * c₀ * Ω) / (kT * d ^ 3) := by
      field_simp
    rw [hLim] at hMul
    refine hMul.congr (fun σ => ?_)
    rw [hStrain σ]
    ring

end Coelestis.Microstructure
