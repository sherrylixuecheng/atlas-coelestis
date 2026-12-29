import CoelestisStatements.Electromagnetism.GroundedImageDirichletAssembly
import CoelestisStatements.Electromagnetism.GroundedImageSphereDistributionJumpAssembly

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
  sorry

end Coelestis.Electromagnetism
