import CoelestisStatements.Microstructure.MullinsSekerkaSeparatedHarmonics

/-!
# MK-12 · Explicit sectoral shape modes at every spherical degree ℓ ≥ 2

With u = cos θ, take the real sectoral harmonic
((1-u^2)^{\ell/2}\cos(\ell\phi)), where ℓ = m + 1. The function is
periodic in azimuth and equals one at (u, φ) = (0, 0). Direct calculation
of the polar and azimuthal derivatives gives the eigenvalue −ℓ(ℓ+1)
away from the poles. Its separated radial extension is harmonic.
In the one-sided linearized Gibbs–Thomson and normal-flux law, using
this actual angular profile and its radial trace gives the predicted
growth threshold in every degree. The remaining azimuthal orders and
spectral completeness of the exterior boundary problem are separate.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.Microstructure

/-- A real sectoral harmonic of degree ℓ = m + 1. -/
noncomputable def mullinsSekerkaSectoral (m : ℕ) (u φ : ℝ) : ℝ :=
  (1 - u ^ 2) ^ (((m : ℝ) + 1) / 2) * Real.cos (((m : ℝ) + 1) * φ)

private theorem sectoral_base_deriv (u : ℝ) :
    HasDerivAt (fun v : ℝ => 1 - v ^ 2) (-2 * u) u := by
  apply (((hasDerivAt_id' u).pow 2).const_sub 1).congr_deriv
  ring

private theorem sectoral_polar_deriv (m : ℕ) (hm : 0 < m) (u φ : ℝ) :
    HasDerivAt (fun v => mullinsSekerkaSectoral m v φ)
      (((-2 * u) * (((m : ℝ) + 1) / 2) *
        (1 - u ^ 2) ^ ((((m : ℝ) + 1) / 2) - 1)) *
        Real.cos (((m : ℝ) + 1) * φ)) u := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact (((sectoral_base_deriv u).rpow_const (p := ((m : ℝ) + 1) / 2)
    (Or.inr (by linarith))).mul_const _)

private theorem sectoral_azimuth_deriv (m : ℕ) (u φ : ℝ) :
    HasDerivAt (mullinsSekerkaSectoral m u)
      ((1 - u ^ 2) ^ (((m : ℝ) + 1) / 2) *
        (-(((m : ℝ) + 1) * Real.sin (((m : ℝ) + 1) * φ)))) φ := by
  have h := ((Real.hasDerivAt_cos (((m : ℝ) + 1) * φ)).comp φ
    ((hasDerivAt_id' φ).const_mul ((m : ℝ) + 1))).const_mul
      ((1 - u ^ 2) ^ (((m : ℝ) + 1) / 2))
  apply h.congr_deriv
  ring

private theorem sectoral_azimuth_second (m : ℕ) (u φ : ℝ) :
    HasDerivAt (deriv (mullinsSekerkaSectoral m u))
      (-(((m : ℝ) + 1) ^ 2) * mullinsSekerkaSectoral m u φ) φ := by
  rw [show deriv (mullinsSekerkaSectoral m u) = fun t =>
      (1 - u ^ 2) ^ (((m : ℝ) + 1) / 2) *
        (-(((m : ℝ) + 1) * Real.sin (((m : ℝ) + 1) * t))) from
    funext fun t => (sectoral_azimuth_deriv m u t).deriv]
  have h := ((((Real.hasDerivAt_sin (((m : ℝ) + 1) * φ)).comp φ
    ((hasDerivAt_id' φ).const_mul ((m : ℝ) + 1))).const_mul ((m : ℝ) + 1)).neg).const_mul
      ((1 - u ^ 2) ^ (((m : ℝ) + 1) / 2))
  apply h.congr_deriv
  unfold mullinsSekerkaSectoral
  ring

private theorem sectoral_polar_flux_deriv (m : ℕ) (hm : 0 < m) (u φ : ℝ)
    (hu : 0 < 1 - u ^ 2) :
    HasDerivAt (fun v => (1 - v ^ 2) * deriv (fun w => mullinsSekerkaSectoral m w φ) v)
      (-((m : ℝ) + 1) * mullinsSekerkaSectoral m u φ +
        ((m : ℝ) + 1) ^ 2 * u ^ 2 / (1 - u ^ 2) * mullinsSekerkaSectoral m u φ) u := by
  let ℓ : ℝ := (m : ℝ) + 1
  let Y (v : ℝ) := mullinsSekerkaSectoral m v φ
  have hOpen : IsOpen {v : ℝ | 0 < 1 - v ^ 2} :=
    isOpen_lt continuous_const (by fun_prop)
  have hNear : ∀ᶠ v in 𝓝 u, 0 < 1 - v ^ 2 := hOpen.mem_nhds hu
  have hRewrite : (fun v => (1 - v ^ 2) * deriv Y v) =ᶠ[𝓝 u]
      (fun v => -ℓ * (v * Y v)) := by
    filter_upwards [hNear] with v hv
    have hD : deriv Y v = (-2 * v) * (ℓ / 2) *
        (1 - v ^ 2) ^ (ℓ / 2 - 1) * Real.cos (ℓ * φ) :=
      (sectoral_polar_deriv m hm v φ).deriv
    rw [hD, Real.rpow_sub_one hv.ne']
    unfold Y mullinsSekerkaSectoral
    dsimp only [ℓ]
    field_simp [hv.ne'] <;> ring
  apply HasDerivAt.congr_of_eventuallyEq _ hRewrite
  apply (((hasDerivAt_id' u).mul (sectoral_polar_deriv m hm u φ)).const_mul (-ℓ)).congr_deriv
  rw [Real.rpow_sub_one hu.ne']
  unfold mullinsSekerkaSectoral
  dsimp only [ℓ]
  field_simp [hu.ne'] <;> ring

/-- The angular eigenvalue of the explicit sectoral mode, away from the poles. -/
theorem mullinsSekerka_sectoral_eigenvalue (m : ℕ) (hm : 0 < m)
    (u φ : ℝ) (hu : 0 < 1 - u ^ 2) :
    mullinsSekerkaAngularLaplace (mullinsSekerkaSectoral m) u φ =
      -((m : ℝ) + 1) * ((m : ℝ) + 2) * mullinsSekerkaSectoral m u φ := by
  unfold mullinsSekerkaAngularLaplace
  rw [(sectoral_polar_flux_deriv m hm u φ hu).deriv, (sectoral_azimuth_second m u φ).deriv]
  field_simp [hu.ne'] <;> ring

/-- The explicit mode is azimuthally periodic and nonzero at the reference equator. -/
theorem mullinsSekerka_sectoral_periodic_normalized (m : ℕ) :
    (∀ u : ℝ, Function.Periodic (mullinsSekerkaSectoral m u) (2 * Real.pi)) ∧
      mullinsSekerkaSectoral m 0 0 = 1 := by
  refine ⟨fun u φ => ?_, by simp [mullinsSekerkaSectoral]⟩
  unfold mullinsSekerkaSectoral
  have h := Real.cos_periodic.nat_mul (m + 1) (((m : ℝ) + 1) * φ)
  have hArg : ((m : ℝ) + 1) * (φ + 2 * Real.pi) =
      ((m : ℝ) + 1) * φ + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [hArg, h]

/-- The sectoral exterior field is harmonic in the spherical chart. -/
theorem mullinsSekerka_sectoral_exterior_harmonic (m : ℕ) (hm : 0 < m)
    (R r u φ : ℝ) (hr : 0 < r) (hu : 0 < 1 - u ^ 2) :
    let F := mullinsSekerkaSeparatedMode m R (mullinsSekerkaSectoral m)
    r ^ 2 * deriv (deriv fun s => F s u φ) r + 2 * r * deriv (fun s => F s u φ) r +
      mullinsSekerkaAngularLaplace (F r) u φ = 0 := by
  exact mullinsSekerka_separated_harmonic m R r u φ (mullinsSekerkaSectoral m) hr
    (fun v => (sectoral_polar_deriv m hm v φ).differentiableAt)
    (fun w => (sectoral_azimuth_deriv m u w).differentiableAt)
    (sectoral_polar_flux_deriv m hm u φ hu).differentiableAt
    (sectoral_azimuth_second m u φ).differentiableAt
    (mullinsSekerka_sectoral_eigenvalue m hm u φ hu)

/-- The sectoral profile realizes the degreewise growth threshold in the linearized
one-sided flux law. The capillary trace uses the actual angular Laplacian. -/
theorem mullinsSekerka_sectoral_growth_threshold (m : ℕ) (hm : 0 < m)
    (Δ Γ R M : ℝ) (hΔ : 0 < Δ) (hR : 0 < R) (hM : 0 < M) :
    let Y := mullinsSekerkaSectoral m
    let G := mullinsSekerkaBaseGradient Δ Γ R
    let A := -Γ * (mullinsSekerkaAngularLaplace Y 0 0 + 2 * Y 0 0) / R ^ 2 - G
    let F := mullinsSekerkaSeparatedMode m R Y
    0 < M * (-2 * G / R + deriv (fun r => A * F r 0 0) R) ↔
      Γ * mullinsSekerkaModeFactor m / Δ < R := by
  let Y := mullinsSekerkaSectoral m
  let G := mullinsSekerkaBaseGradient Δ Γ R
  let A := -Γ * (mullinsSekerkaAngularLaplace Y 0 0 + 2 * Y 0 0) / R ^ 2 - G
  let F := mullinsSekerkaSeparatedMode m R Y
  have hNorm : Y 0 0 = 1 := (mullinsSekerka_sectoral_periodic_normalized m).2
  have hA : A = (m : ℝ) * ((m : ℝ) + 3) * Γ / R ^ 2 - G := by
    change -Γ * (mullinsSekerkaAngularLaplace Y 0 0 + 2 * Y 0 0) / R ^ 2 - G = _
    rw [show mullinsSekerkaAngularLaplace Y 0 0 =
        -((m : ℝ) + 1) * ((m : ℝ) + 2) * Y 0 0 from
      mullinsSekerka_sectoral_eigenvalue m hm 0 0 (by norm_num), hNorm]
    ring
  have hTrace := (mullinsSekerka_separated_trace m R 0 0 Y hR).2.2
  have hD : deriv (fun r => A * F r 0 0) R = A * (-((m : ℝ) + 2) / R) := by
    simpa only [hNorm, mul_one] using (hTrace.const_mul A).deriv
  change 0 < M * (-2 * G / R + deriv (fun r => A * F r 0 0) R) ↔ _
  have hGrowth : M * (-2 * G / R + A * (-((m : ℝ) + 2) / R)) =
      mullinsSekerkaModeGrowth m Δ Γ R M := by
    rw [hA]
    unfold mullinsSekerkaModeGrowth
    dsimp only [G]
    ring
  rw [hD, hGrowth, div_lt_iff₀ hΔ]
  simpa only [mul_comm R Δ] using mullinsSekerkaModeGrowth_pos_iff m Δ Γ R M hm hR hM

end Coelestis.Microstructure
