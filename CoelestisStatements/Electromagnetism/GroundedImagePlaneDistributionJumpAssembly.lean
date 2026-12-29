import CoelestisStatements.Electromagnetism.GroundedImageDistributionAssembly
import CoelestisStatements.Electromagnetism.GroundedImagePlaneTotalChargeAssembly
import LiebThirring.Electrostatics.SlicingGreen
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# EL-18 · Distributional surface charge of the grounded half-space

Zero-extend the grounded-plane image potential from the positive half-space
to all of Euclidean three-space. Its distributional Laplacian consists of
the physical Coulomb pole and the induced plane charge in the Gaussian
normalization. The surface charge uses the conductor normal pointing into
the half-space and the native Euclidean plane area. The grounded trace
eliminates the term involving the normal derivative of the test function.

The proof splits each test into an interior portion and a portion close to
the plane. The former sees the physical pole; the latter uses coordinate
slicing and the fundamental theorem of calculus in the normal coordinate.
-/

set_option autoImplicit false

open MeasureTheory Set Metric TopologicalSpace LineDeriv
open scoped Distributions Laplacian Topology

namespace Coelestis.Electromagnetism

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- Image potential extended by zero into the conductor. -/
noncomputable def groundedPlaneZeroExtension (i : Fin 3) (q : ℝ) (y : 𝔼) : 𝔼 → ℝ :=
  {x : 𝔼 | 0 < x i}.indicator (groundedPlanePotential i q y)

/-- The ambient weak pairing contains both the point charge and the plane charge. -/
theorem grounded_plane_zero_extension_pairing (i : Fin 3) (q : ℝ) (y : 𝔼)
    (hy : 0 < y i) (φ : 𝓓((⊤ : Opens 𝔼), ℝ)) :
    let U := groundedPlaneZeroExtension i q y
    let σ : 𝔼 → ℝ := fun x =>
      groundedImageSurfaceCharge (groundedPlanePotential i q y) x (EuclideanSpace.single i 1)
    Integrable (fun x => U x * Δ (φ : 𝔼 → ℝ) x) ∧
    Integrable (fun x => σ x * φ x) (groundedPlaneArea i) ∧
    (∫ x, U x * Δ (φ : 𝔼 → ℝ) x) =
      -4 * Real.pi * q * φ y - 4 * Real.pi * (∫ x, σ x * φ x ∂groundedPlaneArea i) := by
  sorry

/-- The ambient distributional Laplacian is the bulk source plus the induced plane charge. -/
theorem grounded_plane_zero_extension_poisson_distribution (i : Fin 3) (q : ℝ) (y : 𝔼)
    (hy : 0 < y i) :
    let Ω : Opens 𝔼 := ⊤
    let σ : 𝔼 → ℝ := fun x =>
      groundedImageSurfaceCharge (groundedPlanePotential i q y) x (EuclideanSpace.single i 1)
    LineDeriv.laplacianCLM ℝ 𝔼 𝓓'(Ω, ℝ)
      (Distribution.ofFun Ω (groundedPlaneZeroExtension i q y) volume ⊤) =
      (-4 * Real.pi * q) • (Distribution.delta y : 𝓓'(Ω, ℝ)) -
      (4 * Real.pi) • Distribution.ofFun Ω σ (groundedPlaneArea i) ⊤ := by
  sorry

end Coelestis.Electromagnetism
