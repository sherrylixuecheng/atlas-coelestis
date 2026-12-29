import Coelestis.Electromagnetism.GroundedImageDirichletAssembly
import Coelestis.Electromagnetism.GroundedImageSphereDistributionJumpAssembly

/-!
# EL-18 · Uniqueness of the induced charge on a grounded sphere

An exterior point charge fixes the pole. An admissible correction is harmonic
on the exterior, has the grounded boundary trace, and decays on the closed
exterior. If the zero-extended total satisfies the ambient Poisson equation
with a locally integrable trial surface density, that density agrees with the
canonical induced density almost everywhere for the physical sphere area.

Exterior Dirichlet uniqueness identifies the potential. The common point
source cancels in the ambient Poisson equation, and injectivity of the
distribution associated to a function identifies the two surface densities.
-/

set_option autoImplicit false

open Set Metric MeasureTheory TopologicalSpace LineDeriv
open scoped Distributions

namespace Coelestis.Electromagnetism

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

private theorem ae_on_groundedSphere (c : 𝔼) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ x ∂groundedSphereArea c R, dist x c = R := by
  let p := groundedSphereChart c R
  have hval : Continuous (fun n : Metric.sphere (0 : 𝔼) 1 => (n.val : 𝔼)) :=
    continuous_subtypeVal
  have hscale : Continuous (fun n : Metric.sphere (0 : 𝔼) 1 => R • n.val) :=
    hval.const_smul R
  have hp : Continuous p := continuous_const.add hscale
  have hmeas : MeasurableSet {x : 𝔼 | dist x c = R} := isClosed_sphere.measurableSet
  have hae : ∀ᵐ x ∂Measure.map p (volume : Measure 𝔼).toSphere, dist x c = R := by
    apply (ae_map_iff hp.measurable.aemeasurable hmeas).2
    filter_upwards with n
    have hn : ‖(n.val : 𝔼)‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
    have hv : p n - c = R • n.val := by
      change c + R • n.val - c = R • n.val
      abel
    rw [dist_eq_norm, hv, norm_smul, Real.norm_of_nonneg hR.le, hn, mul_one]
  exact Measure.ae_smul_measure hae (ENNReal.ofReal (R ^ 2))

private theorem canonical_sheet_integrable (c : 𝔼) (R q : ℝ) (y : 𝔼)
    (hR : 0 < R) (hy : R < dist y c) :
    Integrable (groundedSphereSurfaceDensity c R q y) (groundedSphereArea c R) := by
  let b : ContDiffBump c := ⟨R, R + 1, hR, by linarith⟩
  let φ : 𝓓((⊤ : Opens 𝔼), ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, by simp⟩
  have hi := (grounded_sphere_zero_extension_pairing c R q y hR hy φ).2.1
  refine hi.congr ?_
  filter_upwards [ae_on_groundedSphere c hR] with x hx
  have hφ : φ x = 1 := b.one_of_mem_closedBall (by
    change dist x c ≤ R
    exact hx.le)
  rw [hφ, mul_one]

/-- The regular exterior correction fixes the zero extension and any trial
sheet in its joint Poisson law agrees surface-almost everywhere with the
canonical grounded-sphere density. -/
theorem grounded_sphere_admissible_correction_sheet_unique (c : 𝔼) (R q : ℝ)
    (y : 𝔼) (w trial : 𝔼 → ℝ) (hR : 0 < R) (hy : R < dist y c)
    (hw : GroundedCoulombCorrection {x : 𝔼 | R < dist x c} (fun x => q / dist x y) w)
    (htrial : LocallyIntegrable trial (groundedSphereArea c R))
    (hPoisson :
      let Ω : Opens 𝔼 := ⊤
      let U := {x : 𝔼 | R < dist x c}.indicator (fun x => q / dist x y + w x)
      LineDeriv.laplacianCLM ℝ 𝔼 𝓓'(Ω, ℝ)
          (Distribution.ofFun Ω U volume ⊤) =
        (-4 * Real.pi * q) • (Distribution.delta y : 𝓓'(Ω, ℝ)) -
          (4 * Real.pi) • Distribution.ofFun Ω trial (groundedSphereArea c R) ⊤) :
    {x : 𝔼 | R < dist x c}.indicator (fun x => q / dist x y + w x) =
        groundedSphereZeroExtension c R q y ∧
      trial =ᵐ[groundedSphereArea c R] groundedSphereSurfaceDensity c R q y := by
  let O : Set 𝔼 := {x | R < dist x c}
  let U : 𝔼 → ℝ := O.indicator (fun x => q / dist x y + w x)
  let V : 𝔼 → ℝ := groundedSpherePotential c R q y
  let μ := groundedSphereArea c R
  let σ := groundedSphereSurfaceDensity c R q y
  let Ω : Opens 𝔼 := ⊤
  have hwEq := (grounded_sphere_image_dirichlet c q hR hy).2 w hw
  have hU : U = groundedSphereZeroExtension c R q y := by
    funext x
    by_cases hx : x ∈ O
    · have he : w x = V x - q / dist x y := hwEq (subset_closure hx)
      have hu : U x = q / dist x y + w x := indicator_of_mem hx _
      have hV : groundedSphereZeroExtension c R q y x = V x := indicator_of_mem hx _
      rw [hu, he, hV]
      ring
    · exact (indicator_of_notMem hx (fun z => q / dist z y + w z)).trans
        (indicator_of_notMem hx V).symm
  refine ⟨hU, ?_⟩
  let B : 𝓓'(Ω, ℝ) := (-4 * Real.pi * q) • Distribution.delta y
  let sheet (ρ : 𝔼 → ℝ) : 𝓓'(Ω, ℝ) := Distribution.ofFun Ω ρ μ ⊤
  change LineDeriv.laplacianCLM ℝ 𝔼 𝓓'(Ω, ℝ) (Distribution.ofFun Ω U volume ⊤) =
    B - (4 * Real.pi) • sheet trial at hPoisson
  rw [hU] at hPoisson
  have hCanonical : LineDeriv.laplacianCLM ℝ 𝔼 𝓓'(Ω, ℝ)
      (Distribution.ofFun Ω (groundedSphereZeroExtension c R q y) volume ⊤) =
      B - (4 * Real.pi) • sheet σ :=
    grounded_sphere_zero_extension_poisson_distribution c R q y hR hy
  have hScaled : (4 * Real.pi) • sheet trial = (4 * Real.pi) • sheet σ :=
    sub_right_inj.mp (hPoisson.symm.trans hCanonical)
  have hnonzero : (4 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hD : sheet trial = sheet σ := smul_right_injective (𝓓'(Ω, ℝ)) hnonzero hScaled
  have hTrialLoc : LocallyIntegrableOn trial Ω μ := htrial.locallyIntegrableOn _
  have hCanonicalLoc : LocallyIntegrableOn σ Ω μ :=
    (canonical_sheet_integrable c R q y hR hy).locallyIntegrable.locallyIntegrableOn _
  have hs := Distribution.ofFun_injective hTrialLoc hCanonicalLoc hD
  simpa only [Ω, Opens.coe_top, Measure.restrict_univ] using hs

end Coelestis.Electromagnetism
