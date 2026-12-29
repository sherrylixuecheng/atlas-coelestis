import Coelestis.Electromagnetism.GroundedImageDirichletAssembly
import Coelestis.Electromagnetism.GroundedImagePlaneDistributionJumpAssembly

/-!
# EL-18 · Uniqueness of the induced charge on a grounded plane

For a Coulomb pole above the grounded plane, the regular correction obeys
the classical exterior Dirichlet conditions and decays. An ambient Poisson
law for the zero-extended total includes the physical point charge and an
arbitrary locally integrable trial sheet on the actual plane area.

The Dirichlet theorem fixes the potential. Cancelling the common point
source and using injectivity of the distribution associated to a function
then identifies the trial sheet almost everywhere for Euclidean plane area.
-/

set_option autoImplicit false

open Set Metric MeasureTheory TopologicalSpace LineDeriv
open scoped Distributions

namespace Coelestis.Electromagnetism

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- The admissible correction and joint ambient Poisson law fix the
zero-extended potential and the trial sheet on actual plane area. -/
theorem grounded_plane_admissible_correction_sheet_unique (i : Fin 3) (q : ℝ)
    (y : 𝔼) (w trial : 𝔼 → ℝ) (hy : 0 < y i)
    (hw : GroundedCoulombCorrection {x : 𝔼 | 0 < x i} (fun x => q / dist x y) w)
    (htrial : LocallyIntegrable trial (groundedPlaneArea i))
    (hPoisson :
      let Ω : Opens 𝔼 := ⊤
      let U := {x : 𝔼 | 0 < x i}.indicator (fun x => q / dist x y + w x)
      LineDeriv.laplacianCLM ℝ 𝔼 𝓓'(Ω, ℝ)
          (Distribution.ofFun Ω U volume ⊤) =
        (-4 * Real.pi * q) • (Distribution.delta y : 𝓓'(Ω, ℝ)) -
          (4 * Real.pi) • Distribution.ofFun Ω trial (groundedPlaneArea i) ⊤) :
    {x : 𝔼 | 0 < x i}.indicator (fun x => q / dist x y + w x) =
        groundedPlaneZeroExtension i q y ∧
      trial =ᵐ[groundedPlaneArea i] fun x =>
        groundedImageSurfaceCharge (groundedPlanePotential i q y) x (EuclideanSpace.single i 1) := by
  let O : Set 𝔼 := {x | 0 < x i}
  let U : 𝔼 → ℝ := O.indicator (fun x => q / dist x y + w x)
  let V := groundedPlanePotential i q y
  let μ := groundedPlaneArea i
  let σ : 𝔼 → ℝ := fun x => groundedImageSurfaceCharge V x (EuclideanSpace.single i 1)
  let Ω : Opens 𝔼 := ⊤
  have hwEq := (grounded_plane_image_dirichlet i q hy).2 w hw
  have hU : U = groundedPlaneZeroExtension i q y := by
    funext x
    by_cases hx : x ∈ O
    · have he : w x = V x - q / dist x y := hwEq (subset_closure hx)
      have hu : U x = q / dist x y + w x := indicator_of_mem hx _
      have hv : groundedPlaneZeroExtension i q y x = V x := indicator_of_mem hx _
      rw [hu, he, hv]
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
      (Distribution.ofFun Ω (groundedPlaneZeroExtension i q y) volume ⊤) =
      B - (4 * Real.pi) • sheet σ :=
    grounded_plane_zero_extension_poisson_distribution i q y hy
  have hScaled : (4 * Real.pi) • sheet trial = (4 * Real.pi) • sheet σ :=
    sub_right_inj.mp (hPoisson.symm.trans hCanonical)
  have hnonzero : (4 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hD : sheet trial = sheet σ := smul_right_injective (𝓓'(Ω, ℝ)) hnonzero hScaled
  have hTrialLoc : LocallyIntegrableOn trial Ω μ := htrial.locallyIntegrableOn _
  have hCanonicalInt : Integrable σ μ := (grounded_plane_image_total_surface_charge i q y hy).1
  have hCanonicalLoc : LocallyIntegrableOn σ Ω μ := hCanonicalInt.locallyIntegrable.locallyIntegrableOn _
  have hs := Distribution.ofFun_injective hTrialLoc hCanonicalLoc hD
  simpa only [Ω, Opens.coe_top, Measure.restrict_univ] using hs

end Coelestis.Electromagnetism
