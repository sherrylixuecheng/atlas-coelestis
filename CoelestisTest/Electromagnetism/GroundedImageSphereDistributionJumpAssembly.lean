import Coelestis.Electromagnetism.GroundedImageSphereDistributionJumpAssembly
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic

/-! # EL-18 · A spherical surface test away from the physical source -/

set_option autoImplicit false

open MeasureTheory Metric Set TopologicalSpace LineDeriv
open scoped Distributions Laplacian

namespace Coelestis.Electromagnetism

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1

private noncomputable def sphereSource : 𝔼 := EuclideanSpace.single 0 2

private noncomputable def surfaceBump : ContDiffBump (0 : 𝔼) :=
  ⟨1, 3 / 2, zero_lt_one, by norm_num⟩

private noncomputable def surfaceTest : 𝓓((⊤ : Opens 𝔼), ℝ) :=
  ⟨surfaceBump, surfaceBump.contDiff, surfaceBump.hasCompactSupport, by simp⟩

private noncomputable def fixtureDensity : 𝔼 → ℝ :=
  groundedSphereSurfaceDensity 0 1 1 sphereSource

private noncomputable def physicalDensity (n : 𝕊) : ℝ :=
  groundedImageSurfaceCharge (groundedSpherePotential 0 1 1 sphereSource) n.val n.val

private noncomputable def ν : Measure 𝕊 := (volume : Measure 𝔼).toSphere

private theorem source_distance : dist sphereSource (0 : 𝔼) = 2 := by
  norm_num [sphereSource, dist_zero_right, PiLp.norm_single]

private theorem source_exterior : (1 : ℝ) < dist sphereSource (0 : 𝔼) := by
  rw [source_distance]
  norm_num

private theorem test_zero_at_source : surfaceTest sphereSource = 0 := by
  change surfaceBump sphereSource = 0
  apply surfaceBump.zero_of_le_dist
  rw [source_distance]
  norm_num [surfaceBump]

private theorem fixtureArea :
    groundedSphereArea (0 : 𝔼) 1 = Measure.map (Subtype.val : 𝕊 → 𝔼) ν := by
  have hchart : groundedSphereChart (0 : 𝔼) 1 = (Subtype.val : 𝕊 → 𝔼) := by
    funext n
    simp [groundedSphereChart]
  simp [ν, groundedSphereArea, hchart]

private theorem unit_sphere_embedding : MeasurableEmbedding (Subtype.val : 𝕊 → 𝔼) :=
  MeasurableEmbedding.subtypeVal (isClosed_sphere.measurableSet)

private theorem density_on_sphere (n : 𝕊) : fixtureDensity n.val = physicalDensity n := by
  have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hnormal : ‖n.val - (0 : 𝔼)‖⁻¹ • (n.val - 0) = n.val := by simp [hn]
  exact congrArg (groundedImageSurfaceCharge (groundedSpherePotential 0 1 1 sphereSource) n.val)
    hnormal

private theorem test_one_on_sphere (n : 𝕊) : surfaceTest n.val = 1 := by
  change surfaceBump n.val = 1
  apply surfaceBump.one_of_mem_closedBall
  change dist n.val (0 : 𝔼) ≤ 1
  rw [dist_zero_right, mem_sphere_zero_iff_norm.mp n.property] <;> exact le_rfl

private theorem weighted_density_eq :
    (fun n : 𝕊 => (1 : ℝ) ^ 2 * groundedImageSurfaceCharge
      (groundedSpherePotential 0 1 1 sphereSource) (0 + (1 : ℝ) • n.val) n.val) =
      physicalDensity := by
  funext n
  simp only [one_pow, one_mul, zero_add, one_smul, physicalDensity]

private theorem fixtureDensity_integrable :
    Integrable fixtureDensity (groundedSphereArea (0 : 𝔼) 1) := by
  have hweighted : Integrable
      (fun n : 𝕊 => (1 : ℝ) ^ 2 * groundedImageSurfaceCharge
        (groundedSpherePotential 0 1 1 sphereSource) (0 + (1 : ℝ) • n.val) n.val) ν :=
    (grounded_sphere_image_total_surface_charge (0 : 𝔼) 1 1 sphereSource
      zero_lt_one source_exterior).1
  rw [weighted_density_eq] at hweighted
  have hcomp : fixtureDensity ∘ (Subtype.val : 𝕊 → 𝔼) = physicalDensity :=
    funext density_on_sphere
  rw [fixtureArea, unit_sphere_embedding.integrable_map_iff, hcomp]
  exact hweighted

private theorem fixture_total : (∫ n : 𝕊, physicalDensity n ∂ν) = -(1 / 2 : ℝ) := by
  have hTot := (grounded_sphere_image_total_surface_charge (0 : 𝔼) 1 1 sphereSource
    zero_lt_one source_exterior).2
  change (∫ n : 𝕊, (1 : ℝ) ^ 2 * groundedImageSurfaceCharge
    (groundedSpherePotential 0 1 1 sphereSource) (0 + (1 : ℝ) • n.val) n.val ∂ν) =
    -(1 * 1 / dist sphereSource (0 : 𝔼)) at hTot
  rw [weighted_density_eq] at hTot
  simp only [source_distance, one_mul] at hTot
  exact hTot

private theorem fixture_boundary_pairing :
    (∫ x, surfaceTest x • fixtureDensity x ∂groundedSphereArea (0 : 𝔼) 1) = -(1 / 2 : ℝ) := by
  rw [fixtureArea, unit_sphere_embedding.integral_map, ← fixture_total]
  apply integral_congr_ae
  filter_upwards with n
  change surfaceTest n.val • fixtureDensity n.val = physicalDensity n
  rw [test_one_on_sphere, one_smul, density_on_sphere]

private theorem fixture_distribution_pairing :
    LineDeriv.laplacianCLM ℝ 𝔼 𝓓'((⊤ : Opens 𝔼), ℝ)
      (Distribution.ofFun (⊤ : Opens 𝔼) (groundedSphereZeroExtension 0 1 1 sphereSource)
        volume ⊤) surfaceTest = 2 * Real.pi := by
  have hLoc : LocallyIntegrableOn fixtureDensity (⊤ : Opens 𝔼) (groundedSphereArea (0 : 𝔼) 1) :=
    fixtureDensity_integrable.locallyIntegrable.locallyIntegrableOn _
  have hPoisson := grounded_sphere_zero_extension_poisson_distribution
    (0 : 𝔼) 1 1 sphereSource zero_lt_one source_exterior
  have h := congrArg (fun T : 𝓓'((⊤ : Opens 𝔼), ℝ) => T surfaceTest) hPoisson
  change LineDeriv.laplacianCLM ℝ 𝔼 𝓓'((⊤ : Opens 𝔼), ℝ)
      (Distribution.ofFun (⊤ : Opens 𝔼) (groundedSphereZeroExtension 0 1 1 sphereSource)
        volume ⊤) surfaceTest =
    (-4 * Real.pi * 1) * Distribution.delta sphereSource surfaceTest -
      (4 * Real.pi) * Distribution.ofFun (⊤ : Opens 𝔼) fixtureDensity
        (groundedSphereArea (0 : 𝔼) 1) ⊤ surfaceTest at h
  rw [Distribution.delta_apply, Distribution.ofFun_apply hLoc, test_zero_at_source,
    fixture_boundary_pairing] at h
  rw [h]
  ring

/-- The full-space Laplacian has pairing `+2π` on a test equal to one on the
unit sphere and zero at the unit charge two radii away. -/
example :
    surfaceTest sphereSource = 0 ∧
      LineDeriv.laplacianCLM ℝ 𝔼 𝓓'((⊤ : Opens 𝔼), ℝ)
        (Distribution.ofFun (⊤ : Opens 𝔼) (groundedSphereZeroExtension 0 1 1 sphereSource)
          volume ⊤) surfaceTest = 2 * Real.pi :=
  ⟨test_zero_at_source, fixture_distribution_pairing⟩

end Coelestis.Electromagnetism
