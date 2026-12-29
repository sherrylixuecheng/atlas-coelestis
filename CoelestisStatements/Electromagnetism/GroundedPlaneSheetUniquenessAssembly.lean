import CoelestisStatements.Electromagnetism.GroundedImageDirichletAssembly
import CoelestisStatements.Electromagnetism.GroundedImagePlaneDistributionJumpAssembly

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
  sorry

end Coelestis.Electromagnetism
