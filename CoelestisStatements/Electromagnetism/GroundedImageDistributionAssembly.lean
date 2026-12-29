import CoelestisStatements.Electromagnetism.GroundedImagePointSource
import Mathlib.Analysis.Distribution.Distribution

/-!
# EL-18 · The grounded-image Poisson equation as an equality of distributions

On the positive half-space or the exterior of a sphere, the grounded image
potential defines a distribution by integration against smooth, compactly
supported real tests. Its distributional Laplacian is the Dirac distribution
at the physical source times `-4π q`, where `q / dist x y` is the physical
Coulomb pole already present in the image formula. The image charge lies
outside the test domain. We use Mathlib's continuous linear Laplacian from
iterated line derivatives.

Catalogue id: EL-18.
-/

set_option autoImplicit false

open MeasureTheory TopologicalSpace
open scoped Distributions

namespace Coelestis.Electromagnetism

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- Distributional Poisson equation for the grounded-plane image potential,
on the physical half-space. -/
theorem grounded_plane_image_poisson_distribution (i : Fin 3) (q : ℝ) {y : 𝔼}
    (hy : 0 < y i) :
    let Ω : Opens 𝔼 := ⟨{x : 𝔼 | 0 < x i},
      isOpen_lt continuous_const (EuclideanSpace.proj i).continuous⟩
    LineDeriv.laplacianCLM ℝ 𝔼 𝓓'(Ω, ℝ)
        (Distribution.ofFun Ω (groundedPlanePotential i q y) volume ⊤) =
      (-4 * Real.pi * q) • (Distribution.delta y : 𝓓'(Ω, ℝ)) := by
  sorry

/-- Distributional Poisson equation for the grounded-sphere image potential,
on its exterior. -/
theorem grounded_sphere_image_poisson_distribution (c : 𝔼) {R : ℝ} (q : ℝ) {y : 𝔼}
    (hR : 0 < R) (hy : R < dist y c) :
    let Ω : Opens 𝔼 := ⟨{x : 𝔼 | R < dist x c},
      isOpen_lt continuous_const (continuous_id.dist continuous_const)⟩
    LineDeriv.laplacianCLM ℝ 𝔼 𝓓'(Ω, ℝ)
        (Distribution.ofFun Ω (groundedSpherePotential c R q y) volume ⊤) =
      (-4 * Real.pi * q) • (Distribution.delta y : 𝓓'(Ω, ℝ)) := by
  sorry

end Coelestis.Electromagnetism
