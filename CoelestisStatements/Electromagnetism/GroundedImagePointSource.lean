import CoelestisStatements.Electromagnetism.GroundedImageDirichletAssembly
import Mathlib.Analysis.Distribution.TestFunction

/-!
# EL-18 · Point-source normalization of grounded image potentials

The plane image and the Kelvin image for an exterior sphere have a locally
integrable Coulomb pole at the physical charge. For a smooth real test function
with compact support in the physical domain, pairing the potential with the
test function's Laplacian gives `-4π q` times the test value at the charge.
Here `q` is the coefficient of `q / dist x y`, in the normalization of the
existing image potentials.

The absolute integrability and pairing follow by applying the Coulomb
fundamental-solution identity to each pole. The test vanishes at the image
point, which lies outside the physical domain. The weak equation is stated
through the integral pairing on test functions.

Catalogue id: EL-18.
-/

set_option autoImplicit false

open MeasureTheory TopologicalSpace
open scoped Distributions Laplacian

namespace Coelestis.Electromagnetism

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- The grounded-plane potential has exactly the physical point source when
paired against tests compactly supported in the positive half-space. -/
theorem grounded_plane_image_point_source (i : Fin 3) (q : ℝ) {y : 𝔼} (hy : 0 < y i)
    (φ : 𝓓((⟨{x : 𝔼 | 0 < x i},
      isOpen_lt continuous_const (EuclideanSpace.proj i).continuous⟩ : Opens 𝔼), ℝ)) :
    Integrable (fun x => groundedPlanePotential i q y x * Δ (φ : 𝔼 → ℝ) x) ∧
      (∫ x, groundedPlanePotential i q y x * Δ (φ : 𝔼 → ℝ) x) = -4 * Real.pi * q * φ y := by
  sorry

/-- The grounded-sphere potential has exactly the physical point source when
paired against tests compactly supported in the exterior of the sphere. -/
theorem grounded_sphere_image_point_source (c : 𝔼) {R : ℝ} (q : ℝ) {y : 𝔼}
    (hR : 0 < R) (hy : R < dist y c)
    (φ : 𝓓((⟨{x : 𝔼 | R < dist x c},
      isOpen_lt continuous_const (continuous_id.dist continuous_const)⟩ : Opens 𝔼), ℝ)) :
    Integrable (fun x => groundedSpherePotential c R q y x * Δ (φ : 𝔼 → ℝ) x) ∧
      (∫ x, groundedSpherePotential c R q y x * Δ (φ : 𝔼 → ℝ) x) = -4 * Real.pi * q * φ y := by
  sorry

end Coelestis.Electromagnetism
