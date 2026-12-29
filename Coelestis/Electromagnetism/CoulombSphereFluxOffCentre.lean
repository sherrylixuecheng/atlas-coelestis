import Conjectures.PerdewSunFx.N2Bridge.SphereProjection
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Gauss flux of a point charge through a sphere, charge anywhere (EL-02, EL-47)

**Theory.** Gauss's law in integral form for a point charge and a curved closed surface: the
outward flux of the Coulomb field `E(y) = q (y − r₀) / (4π ε ‖y − r₀‖³)` through the sphere
`‖y‖ = R` is `q/ε` when the charge is inside (`‖r₀‖ < R`) and `0` when it is outside
(`‖r₀‖ > R`). This extends EL-47 (centred sphere) to every position of the charge off the
sphere.

**Setting.** Euclidean space `ℝ³`; the sphere is parametrised by the unit sphere, `y = R n`, with
outward normal `n` and area element `R² dΩ`, `dΩ` the surface measure `volume.toSphere` (total
mass `4π`). `ε > 0`, `R > 0`; the charge is not on the sphere (`‖r₀‖ ≠ R`). The section
`RadialSurface` at the end extends the enclosed-charge case to every star-shaped `C¹` closed
surface (solid-angle argument). Not covered: the charge on the sphere, closed surfaces that a ray
from the charge meets more than once, and a charge outside a non-spherical surface (these need a
divergence theorem on bounded `C¹` domains).

**Proof.** With `ρ = ‖r₀‖`, `w = r₀/ρ` and `u = n · w`, the normal component is
`R² (R − ρu) / (R² − 2Rρu + ρ²)^{3/2}` times `q/(4πε)`, a function of `u` alone, so Archimedes'
hat-box theorem (FormalChem `PerdewSunFx.N2.sphereArea_integral_inner`) reduces the flux to
`2π ∫_{−1}^{1}` (the profile is clamped to `[−1, 1]` to make it continuous on `ℝ`). With
`D(u) = R² − 2Rρu + ρ²`, an antiderivative of `(R − ρu)/D^{3/2}` is `(Ru − ρ)/(R² √D)`, valid for
every `ρ ≥ 0` (a centred charge needs no separate case: any unit axis works); at `u = ±1`,
`√D = |R ∓ ρ|`, which gives `2/R²` inside and `0` outside.

Catalogue: extension of EL-02 (host entry to be decided by the owner; see R-EL02/REPORT.md).
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory
open scoped RealInnerProductSpace

/-- Outward flux of the Coulomb field of a charge `q` at `r₀` through the sphere of radius `R`
about the origin: `∫_{S²} R² E(R n) · n dΩ`. -/
noncomputable def sphereCoulombFlux (q ε R : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    R ^ 2 * ⟪(q / (4 * Real.pi * ε * ‖R • n.val - r₀‖ ^ 3)) • (R • n.val - r₀), n.val⟫
    ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere

-- ==== appended: R-EL02 contract definitions (Claude Opus 5.5 medium, 2026-12-26); see the
-- RadialSurface section at the end. Placed here, before any proof-only definition. ====

section RadialSurfaceDefs

open Matrix

/-- Unit radial direction `n(θ, φ) = (sin θ cos φ, sin θ sin φ, cos θ)` in spherical angles. -/
noncomputable def sphDir (θ φ : ℝ) : Fin 3 → ℝ :=
  ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- The surface `σ(θ, φ) = h(θ, φ) n(θ, φ)`, a radial graph over the sphere of directions about
the charge at the origin. -/
noncomputable def radialSurface (h : ℝ → ℝ → ℝ) (θ φ : ℝ) : Fin 3 → ℝ :=
  h θ φ • sphDir θ φ

/-- Dimensionless Coulomb field `x/|x|³` of a unit charge at the origin, with the Euclidean
length `|x| = √(x · x)`. -/
noncomputable def coulombField3 (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (Real.sqrt (x ⬝ᵥ x) ^ 3)⁻¹ • x

/-- Flux of `x/|x|³` through the parametrised surface `σ = radialSurface h`, oriented by
`∂θσ × ∂φσ`: `∫_0^π ∫_0^{2π} E(σ) · (∂θσ × ∂φσ) dφ dθ`. -/
noncomputable def radialSurfaceFlux (h : ℝ → ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    coulombField3 (radialSurface h θ φ) ⬝ᵥ
      (deriv (fun t => radialSurface h t φ) θ ⨯₃ deriv (fun t => radialSurface h θ t) φ)

end RadialSurfaceDefs

-- ==== rewritten: R-EL02 (Claude Opus 5.5 medium, 2026-12-26), independent proof of the
-- off-centre sphere flux (owner 2026-12-26); statements unchanged. ====

/-- Proof auxiliary: `(Ru − ρ)/(R² √(R² + ρ² − 2Rρu))`, an antiderivative of the axial profile. -/
private noncomputable def gaussAxialPrim (R ρ u : ℝ) : ℝ :=
  (R * u - ρ) / (R ^ 2 * Real.sqrt (R ^ 2 + ρ ^ 2 - 2 * R * ρ * u))

/-- Off the sphere, the squared distance `R² + ρ² − 2Rρu` from `R n` to the charge is positive
for `u ≤ 1`: it exceeds `(R − ρ)²` by `2Rρ(1 − u)`. -/
private theorem gaussAxial_dist_pos {R ρ u : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ) (hne : ρ ≠ R)
    (hu : u ≤ 1) : 0 < R ^ 2 + ρ ^ 2 - 2 * R * ρ * u := by
  have hsq : 0 < (R - ρ) ^ 2 := by
    have : R - ρ ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    positivity
  have hgap : 0 ≤ 2 * (R * ρ) * (1 - u) :=
    mul_nonneg (mul_nonneg zero_le_two (mul_nonneg hR.le hρ)) (sub_nonneg.2 hu)
  nlinarith

private theorem hasDerivAt_gaussAxialPrim {R ρ u : ℝ} (hR : 0 < R)
    (hD : 0 < R ^ 2 + ρ ^ 2 - 2 * R * ρ * u) :
    HasDerivAt (gaussAxialPrim R ρ)
      ((R - ρ * u) / Real.sqrt (R ^ 2 + ρ ^ 2 - 2 * R * ρ * u) ^ 3) u := by
  have hlin : HasDerivAt (fun v => R ^ 2 + ρ ^ 2 - 2 * R * ρ * v) (-(2 * R * ρ)) u := by
    simpa using ((hasDerivAt_id u).const_mul (2 * R * ρ)).const_sub (R ^ 2 + ρ ^ 2)
  have hnum : HasDerivAt (fun v => R * v - ρ) R u := by
    simpa using ((hasDerivAt_id u).const_mul R).sub_const ρ
  have hden := (hlin.sqrt hD.ne').const_mul (R ^ 2)
  set S := Real.sqrt (R ^ 2 + ρ ^ 2 - 2 * R * ρ * u) with hSdef
  have hS : 0 < S := Real.sqrt_pos.2 hD
  have hS2 : S ^ 2 = R ^ 2 + ρ ^ 2 - 2 * R * ρ * u := Real.sq_sqrt hD.le
  have hq := hnum.div hden (by positivity)
  have hfun : gaussAxialPrim R ρ =
      fun v => (R * v - ρ) / (R ^ 2 * Real.sqrt (R ^ 2 + ρ ^ 2 - 2 * R * ρ * v)) := rfl
  rw [hfun]
  refine hq.congr_deriv ?_
  rw [← hSdef]
  have hN : R * (R ^ 2 * S) - (R * u - ρ) * (R ^ 2 * (-(2 * R * ρ) / (2 * S))) =
      (R ^ 3 * S ^ 2 + R ^ 3 * ρ * (R * u - ρ)) / S := by
    field_simp
    ring
  rw [hN, div_div, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination R ^ 3 * S ^ 3 * hS2

/-- The axial integral `∫_{−1}^{1} (R − ρu)/(R² + ρ² − 2Rρu)^{3/2} du` is `2/R²` when `ρ < R` and
`0` when `ρ > R`. -/
private theorem gaussAxial_integral {R ρ : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ) (hne : ρ ≠ R) :
    ∫ u in (-1 : ℝ)..1, (R - ρ * u) / Real.sqrt (R ^ 2 + ρ ^ 2 - 2 * R * ρ * u) ^ 3 =
      if ρ < R then 2 / R ^ 2 else 0 := by
  have hD : ∀ u ∈ Set.uIcc (-1 : ℝ) 1, 0 < R ^ 2 + ρ ^ 2 - 2 * R * ρ * u := fun u hu => by
    rw [Set.uIcc_of_le (by norm_num)] at hu
    exact gaussAxial_dist_pos hR hρ hne hu.2
  have hcont : ContinuousOn
      (fun u => (R - ρ * u) / Real.sqrt (R ^ 2 + ρ ^ 2 - 2 * R * ρ * u) ^ 3)
      (Set.uIcc (-1 : ℝ) 1) :=
    ContinuousOn.div (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
      ((Real.continuous_sqrt.comp (by fun_prop :
        Continuous fun u : ℝ => R ^ 2 + ρ ^ 2 - 2 * R * ρ * u)).pow 3).continuousOn
      fun u hu => pow_ne_zero 3 (Real.sqrt_pos.2 (hD u hu)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => hasDerivAt_gaussAxialPrim hR (hD u hu)) hcont.intervalIntegrable]
  have e1 : R ^ 2 + ρ ^ 2 - 2 * R * ρ * 1 = (R - ρ) ^ 2 := by ring
  have e2 : R ^ 2 + ρ ^ 2 - 2 * R * ρ * (-1) = (R + ρ) ^ 2 := by ring
  have hRρ : 0 < R + ρ := by linarith
  simp only [gaussAxialPrim, e1, e2, Real.sqrt_sq_eq_abs, abs_of_pos hRρ]
  split_ifs with hlt
  · rw [abs_of_pos (sub_pos.2 hlt)]
    have : R - ρ ≠ 0 := by linarith
    field_simp
    ring
  · have hgt : R < ρ := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne)
    rw [abs_of_neg (sub_neg.2 hgt)]
    have : R - ρ ≠ 0 := by linarith
    field_simp
    ring

/-- On the sphere, with the charge at `ρ w` (`‖w‖ = 1`), the normal flux density depends on
`u = ⟪n, w⟫` only. -/
private theorem gaussAxial_density (q ε R ρ : ℝ) {n w : EuclideanSpace ℝ (Fin 3)}
    (hn : ‖n‖ = 1) (hw : ‖w‖ = 1) :
    R ^ 2 * ⟪(q / (4 * Real.pi * ε * ‖R • n - ρ • w‖ ^ 3)) • (R • n - ρ • w), n⟫ =
      q / (4 * Real.pi * ε) * R ^ 2 *
        ((R - ρ * ⟪n, w⟫) / Real.sqrt (R ^ 2 + ρ ^ 2 - 2 * R * ρ * ⟪n, w⟫) ^ 3) := by
  have hsq : ‖R • n - ρ • w‖ ^ 2 = R ^ 2 + ρ ^ 2 - 2 * R * ρ * ⟪n, w⟫ := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, hn, hw, real_inner_smul_left, real_inner_smul_right]
    ring
  have hnorm : ‖R • n - ρ • w‖ = Real.sqrt (R ^ 2 + ρ ^ 2 - 2 * R * ρ * ⟪n, w⟫) := by
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hin : ⟪R • n - ρ • w, n⟫ = R - ρ * ⟪n, w⟫ := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hn, real_inner_comm n w]
    ring
  rw [real_inner_smul_left, hin, hnorm]
  ring

/-- **Gauss's law through a sphere, charge inside or outside.** For `ε > 0`, `R > 0` and a
charge at `r₀` with `‖r₀‖ ≠ R`, the outward flux through the sphere `‖y‖ = R` is `q/ε` if the
charge is inside and `0` if it is outside. -/
theorem sphereCoulombFlux_eq {q ε R : ℝ} (hε : 0 < ε) (hR : 0 < R)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hne : ‖r₀‖ ≠ R) :
    sphereCoulombFlux q ε R r₀ = if ‖r₀‖ < R then q / ε else 0 := by
  -- choose a unit axis `w` through the charge (any unit vector if the charge is at the centre)
  obtain ⟨w, hw, hr₀⟩ : ∃ w : EuclideanSpace ℝ (Fin 3), ‖w‖ = 1 ∧ r₀ = ‖r₀‖ • w := by
    by_cases h0 : r₀ = 0
    · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [h0]⟩
    · have hn0 : ‖r₀‖ ≠ 0 := norm_ne_zero_iff.2 h0
      refine ⟨‖r₀‖⁻¹ • r₀, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn0]
      · rw [smul_smul, mul_inv_cancel₀ hn0, one_smul]
  set ρ := ‖r₀‖ with hρdef
  have hρ : 0 ≤ ρ := norm_nonneg _
  set c := q / (4 * Real.pi * ε) * R ^ 2 with hc
  let g : ℝ → ℝ := fun u =>
    c * ((R - ρ * u) / Real.sqrt (R ^ 2 + ρ ^ 2 - 2 * R * ρ * u) ^ 3)
  have hg : ContinuousOn g (Set.Icc (-1) 1) :=
    continuousOn_const.mul (ContinuousOn.div
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
      ((Real.continuous_sqrt.comp (by fun_prop :
        Continuous fun u : ℝ => R ^ 2 + ρ ^ 2 - 2 * R * ρ * u)).pow 3).continuousOn
      fun u hu => pow_ne_zero 3 (Real.sqrt_pos.2 (gaussAxial_dist_pos hR hρ hne hu.2)).ne')
  -- extend the axial profile continuously to `ℝ` by clamping `u` to `[−1, 1]`
  let f : ℝ → ℝ := fun u => g (max (-1) (min 1 u))
  have hclamp : ∀ u, max (-1) (min 1 u) ∈ Set.Icc (-1 : ℝ) 1 := fun u =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hf : Continuous f := hg.comp_continuous (by fun_prop) hclamp
  have hfg : ∀ u ∈ Set.Icc (-1 : ℝ) 1, f u = g u := fun u hu => by
    simp only [f, min_eq_right hu.2, max_eq_right hu.1]
  let wS : PerdewSunFx.N2.UnitSphere3 := ⟨w, mem_sphere_zero_iff_norm.2 hw⟩
  have hpt : (fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      R ^ 2 * ⟪(q / (4 * Real.pi * ε * ‖R • n.val - r₀‖ ^ 3)) • (R • n.val - r₀), n.val⟫) =
      fun n => f ⟪n.val, wS.val⟫ := by
    funext n
    have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.1 n.2
    have hu : ⟪n.val, w⟫ ∈ Set.Icc (-1 : ℝ) 1 := by
      have := abs_real_inner_le_norm n.val w
      rw [hn, hw, one_mul] at this
      exact abs_le.1 this
    rw [hfg _ hu, hr₀, gaussAxial_density q ε R ρ hn hw]
  unfold sphereCoulombFlux
  rw [hpt]
  have H := PerdewSunFx.N2.sphereArea_integral_inner wS f hf
  rw [PerdewSunFx.N2.sphereArea] at H
  rw [H]
  have hint : ∫ u in (-1 : ℝ)..1, f u = c * (if ρ < R then 2 / R ^ 2 else 0) := by
    rw [← gaussAxial_integral hR hρ hne, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hu
    exact hfg u hu
  rw [hint, hc]
  split_ifs
  · field_simp
    ring
  · simp

/-- Inside: the flux through a sphere enclosing the charge is `q/ε`. -/
theorem sphereCoulombFlux_inside {q ε R : ℝ} (hε : 0 < ε) (hR : 0 < R)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hin : ‖r₀‖ < R) : sphereCoulombFlux q ε R r₀ = q / ε := by
  simpa [hin] using sphereCoulombFlux_eq (q := q) hε hR hin.ne

/-- Outside: the flux through a sphere not enclosing the charge is `0`. -/
theorem sphereCoulombFlux_outside {q ε R : ℝ} (hε : 0 < ε) (hR : 0 < R)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hout : R < ‖r₀‖) : sphereCoulombFlux q ε R r₀ = 0 := by
  simpa [not_lt.2 hout.le] using sphereCoulombFlux_eq (q := q) hε hR hout.ne'

-- ==== appended: R-EL02 (Claude Opus 5.5 medium, 2026-12-26) ====

/-!
## EL-02 restore: Gauss flux through a star-shaped `C¹` closed surface

The solid-angle argument for Gauss's law. A closed surface that every ray from the charge (at the
origin) meets once is a radial graph `σ(θ, φ) = h(θ, φ) n(θ, φ)` over the spherical angles, with
`n = (sin θ cos φ, sin θ sin φ, cos θ)` and `h > 0`. Its flux is the parametric surface integral
`∫_0^π ∫_0^{2π} E(σ) · (∂θσ × ∂φσ) dφ dθ` (orientation `∂θσ × ∂φσ`, outward), with no surface
measure theory beyond iterated interval integrals.

* `radialSurface_flux_density`: for `h` positive and `C¹`, the integrand is `sin θ` for every `h`:
  with `∂θσ = h_θ n + h n_θ` and `∂φσ = h_φ n + h n_φ`, the terms containing `n` drop out of the
  triple product with `σ = h n`, `n · (n_θ × n_φ) = sin θ`, and `|σ|³ = h³` cancels `h³`.
* `radialSurfaceFlux_eq`: the flux is `∫_0^π ∫_0^{2π} sin θ = 4π` (full solid angle).
* `starSurfaceFlux_eq`: the same for the closed surface `{g(n) n : |n| = 1}` with `g` `C¹` on `ℝ³`
  and positive on the unit sphere.
* `radialSurfaceFlux_SI`: with the prefactor `q/(4π ε)` the flux is `q/ε`.

Version: unit charge at the origin inside a star-shaped surface; the theorem does not need the
parametrisation to close up (periodicity in `φ` or constancy at the poles), so it covers every
star-shaped closed surface whose radius function is `C¹` in the angles. Not covered: surfaces
that a ray meets more than once, and charges outside a general surface (both need a divergence
theorem on bounded `C¹` domains).
-/

section RadialSurface

open Matrix

private theorem hasDerivAt_sphDir_theta (θ φ : ℝ) :
    HasDerivAt (fun t => sphDir t φ)
      ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ] θ := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [sphDir] using (Real.hasDerivAt_sin θ).mul_const (Real.cos φ)
  · simpa [sphDir] using (Real.hasDerivAt_sin θ).mul_const (Real.sin φ)
  · simpa [sphDir] using Real.hasDerivAt_cos θ

private theorem hasDerivAt_sphDir_phi (θ φ : ℝ) :
    HasDerivAt (fun t => sphDir θ t)
      ![-(Real.sin θ * Real.sin φ), Real.sin θ * Real.cos φ, 0] φ := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [sphDir] using (Real.hasDerivAt_cos φ).const_mul (Real.sin θ)
  · simpa [sphDir] using (Real.hasDerivAt_sin φ).const_mul (Real.sin θ)
  · simpa [sphDir] using hasDerivAt_const φ (Real.cos θ)

/-- The solid-angle identity: for a positive `C¹` radius function, the flux density
`E(σ) · (∂θσ × ∂φσ)` of the unit charge through the radial graph is `sin θ`, the density of solid
angle, whatever `h` is. -/
theorem radialSurface_flux_density {h : ℝ → ℝ → ℝ} (hh : ContDiff ℝ 1 (Function.uncurry h))
    (hpos : ∀ θ φ, 0 < h θ φ) (θ φ : ℝ) :
    coulombField3 (radialSurface h θ φ) ⬝ᵥ
      (deriv (fun t => radialSurface h t φ) θ ⨯₃ deriv (fun t => radialSurface h θ t) φ) =
      Real.sin θ := by
  have hd : Differentiable ℝ (Function.uncurry h) := hh.differentiable one_ne_zero
  have hθ : DifferentiableAt ℝ (fun t => h t φ) θ := by
    have hcomp := (hd (θ, φ)).comp θ
      (differentiableAt_id.prodMk (differentiableAt_const φ) :
        DifferentiableAt ℝ (fun t : ℝ => (t, φ)) θ)
    exact hcomp
  have hφ : DifferentiableAt ℝ (fun t => h θ t) φ := by
    have hcomp := (hd (θ, φ)).comp φ
      ((differentiableAt_const θ).prodMk differentiableAt_id :
        DifferentiableAt ℝ (fun t : ℝ => (θ, t)) φ)
    exact hcomp
  have dθ : deriv (fun t => h t φ • sphDir t φ) θ =
      h θ φ • ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ] +
        deriv (fun t => h t φ) θ • sphDir θ φ :=
    (hθ.hasDerivAt.smul (hasDerivAt_sphDir_theta θ φ)).deriv
  have dφ : deriv (fun t => h θ t • sphDir θ t) φ =
      h θ φ • ![-(Real.sin θ * Real.sin φ), Real.sin θ * Real.cos φ, 0] +
        deriv (fun t => h θ t) φ • sphDir θ φ :=
    (hφ.hasDerivAt.smul (hasDerivAt_sphDir_phi θ φ)).deriv
  simp only [radialSurface]
  rw [dθ, dφ]
  set a := deriv (fun t => h t φ) θ
  set b := deriv (fun t => h θ t) φ
  set r := h θ φ with hr
  have hr0 : 0 < r := hpos θ φ
  have hs : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hc : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have hnn : (r • sphDir θ φ) ⬝ᵥ (r • sphDir θ φ) = r ^ 2 := by
    simp only [sphDir, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination r ^ 2 * (Real.sin θ ^ 2) * hc + r ^ 2 * hs
  have hsq : Real.sqrt ((r • sphDir θ φ) ⬝ᵥ (r • sphDir θ φ)) = r := by
    rw [hnn, Real.sqrt_sq hr0.le]
  unfold coulombField3
  rw [hsq, smul_dotProduct]
  have htrip : (r • sphDir θ φ) ⬝ᵥ
      ((r • ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ] + a • sphDir θ φ) ⨯₃
        (r • ![-(Real.sin θ * Real.sin φ), Real.sin θ * Real.cos φ, 0] + b • sphDir θ φ)) =
      r ^ 3 * Real.sin θ := by
    simp only [sphDir, cross_apply, dotProduct, Fin.sum_univ_three, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (r ^ 3 * Real.sin θ * (Real.sin φ ^ 2 + Real.cos φ ^ 2)) * hs +
      r ^ 3 * Real.sin θ * hc
  rw [htrip, smul_eq_mul]
  field_simp

/-- **Gauss's law through a star-shaped `C¹` surface.** For a positive `C¹` radius function `h`,
the flux of `x/|x|³` through the radial graph `σ = h n` over `0 ≤ θ ≤ π`, `0 ≤ φ ≤ 2π` is `4π`,
the full solid angle, independently of `h`. -/
theorem radialSurfaceFlux_eq {h : ℝ → ℝ → ℝ} (hh : ContDiff ℝ 1 (Function.uncurry h))
    (hpos : ∀ θ φ, 0 < h θ φ) : radialSurfaceFlux h = 4 * Real.pi := by
  unfold radialSurfaceFlux
  simp_rw [radialSurface_flux_density hh hpos]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [intervalIntegral.integral_const_mul, integral_sin,
    Real.cos_zero, Real.cos_pi]
  ring

/-- With the Coulomb prefactor `q/(4π ε)` and `ε > 0`, the flux through the star-shaped surface
is `q/ε`. -/
theorem radialSurfaceFlux_SI {h : ℝ → ℝ → ℝ} (hh : ContDiff ℝ 1 (Function.uncurry h))
    (hpos : ∀ θ φ, 0 < h θ φ) (q ε : ℝ) (hε : 0 < ε) :
    q / (4 * Real.pi * ε) * radialSurfaceFlux h = q / ε := by
  rw [radialSurfaceFlux_eq hh hpos]
  field_simp [Real.pi_ne_zero, hε.ne']

/-- `n(θ, φ)` is a unit vector: `n · n = 1`. -/
private theorem sphDir_dot_self (θ φ : ℝ) : sphDir θ φ ⬝ᵥ sphDir θ φ = 1 := by
  simp only [sphDir, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination Real.sin θ ^ 2 * Real.sin_sq_add_cos_sq φ + Real.sin_sq_add_cos_sq θ

/-- **Gauss's law for a closed star-shaped `C¹` surface.** If `g` is `C¹` on `ℝ³` and positive on
the unit sphere, the closed surface `{g(n) n : |n| = 1}` around the unit charge at the origin,
parametrised by spherical angles, carries flux `4π`. -/
theorem starSurfaceFlux_eq {g : (Fin 3 → ℝ) → ℝ} (hg : ContDiff ℝ 1 g)
    (hpos : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → 0 < g x) :
    radialSurfaceFlux (fun θ φ => g (sphDir θ φ)) = 4 * Real.pi := by
  refine radialSurfaceFlux_eq ?_ fun θ φ => hpos _ (sphDir_dot_self θ φ)
  have hdir : ContDiff ℝ 1 (fun p : ℝ × ℝ => sphDir p.1 p.2) := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · simpa [sphDir] using (Real.contDiff_sin.comp contDiff_fst).mul
        (Real.contDiff_cos.comp contDiff_snd)
    · simpa [sphDir] using (Real.contDiff_sin.comp contDiff_fst).mul
        (Real.contDiff_sin.comp contDiff_snd)
    · convert Real.contDiff_cos.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)) using 1
      ext p
      simp [sphDir]
  exact hg.comp hdir

end RadialSurface

end Coelestis.Electromagnetism
