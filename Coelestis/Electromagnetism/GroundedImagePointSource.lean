import Coelestis.Electromagnetism.GroundedImageDirichletAssembly
import LiebThirring.Analysis.FundamentalSolution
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

private theorem coulomb_pole_pairing (q : ℝ) (y : 𝔼) {φ : 𝔼 → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hSupport : HasCompactSupport φ) :
    Integrable (fun x => (q / dist x y) * Δ φ x) ∧
      (∫ x, (q / dist x y) * Δ φ x) = -4 * Real.pi * q * φ y := by
  have hInt := LiebThirring.integrable_inv_norm_sub_mul_laplacian hφ hSupport y
  have hPair := LiebThirring.integral_inv_norm_sub_mul_laplacian hφ hSupport y
  simp only [div_eq_mul_inv, dist_eq_norm, mul_assoc]
  refine ⟨hInt.const_mul q, ?_⟩
  rw [integral_const_mul, hPair]
  ring

private theorem image_pairing {Ω : Opens 𝔼} (φ : 𝓓(Ω, ℝ)) (q qImage : ℝ)
    (y a : 𝔼) (ha : a ∉ Ω) :
    Integrable (fun x => (q / dist x y - qImage / dist x a) * Δ (φ : 𝔼 → ℝ) x) ∧
      (∫ x, (q / dist x y - qImage / dist x a) * Δ (φ : 𝔼 → ℝ) x) =
        -4 * Real.pi * q * φ y := by
  have hφ : ContDiff ℝ 2 (φ : 𝔼 → ℝ) := φ.contDiff.of_le (by simp)
  obtain ⟨hRealInt, hRealPair⟩ := coulomb_pole_pairing q y hφ φ.hasCompactSupport
  obtain ⟨hImageInt, hImagePair⟩ := coulomb_pole_pairing qImage a hφ φ.hasCompactSupport
  have hZero : φ a = 0 := φ.zero_on_compl ha
  simp only [sub_mul]
  refine ⟨hRealInt.sub hImageInt, ?_⟩
  rw [integral_sub hRealInt hImageInt, hRealPair, hImagePair, hZero, mul_zero, sub_zero]


/-- The grounded-plane potential has exactly the physical point source when
paired against tests compactly supported in the positive half-space. -/
theorem grounded_plane_image_point_source (i : Fin 3) (q : ℝ) {y : 𝔼} (hy : 0 < y i)
    (φ : 𝓓((⟨{x : 𝔼 | 0 < x i},
      isOpen_lt continuous_const (EuclideanSpace.proj i).continuous⟩ : Opens 𝔼), ℝ)) :
    Integrable (fun x => groundedPlanePotential i q y x * Δ (φ : 𝔼 → ℝ) x) ∧
      (∫ x, groundedPlanePotential i q y x * Δ (φ : 𝔼 → ℝ) x) = -4 * Real.pi * q * φ y := by
  exact image_pairing φ q q y (PDE.Common.coordinateReflection i y)
    (not_lt.mpr (grounded_plane_image i q hy).1.le)

/-- The grounded-sphere potential has exactly the physical point source when
paired against tests compactly supported in the exterior of the sphere. -/
theorem grounded_sphere_image_point_source (c : 𝔼) {R : ℝ} (q : ℝ) {y : 𝔼}
    (hR : 0 < R) (hy : R < dist y c)
    (φ : 𝓓((⟨{x : 𝔼 | R < dist x c},
      isOpen_lt continuous_const (continuous_id.dist continuous_const)⟩ : Opens 𝔼), ℝ)) :
    Integrable (fun x => groundedSpherePotential c R q y x * Δ (φ : 𝔼 → ℝ) x) ∧
      (∫ x, groundedSpherePotential c R q y x * Δ (φ : 𝔼 → ℝ) x) = -4 * Real.pi * q * φ y := by
  exact image_pairing φ q (q * R / dist y c) y (EuclideanGeometry.inversion c R y)
    (not_lt.mpr (grounded_sphere_image c q hR hy).1.le)

end Coelestis.Electromagnetism
