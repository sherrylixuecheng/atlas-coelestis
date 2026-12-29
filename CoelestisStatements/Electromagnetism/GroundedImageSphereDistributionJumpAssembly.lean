import CoelestisStatements.Electromagnetism.GroundedImageDistributionAssembly
import CoelestisStatements.Electromagnetism.GroundedImageSurfaceChargeAssembly
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# EL-18 · Distributional induced charge of a grounded sphere

Extend the exterior Kelvin image potential by zero inside the conductor.
The full ambient Laplacian is the physical charge plus the induced spherical
surface distribution in the Gaussian convention. The physical area is the
unit solid-angle measure transported to the sphere with its radius-squared
factor. The conductor normal points radially into the exterior. The
grounded value eliminates the differentiated-test contribution.
-/

set_option autoImplicit false

open MeasureTheory Set Metric TopologicalSpace LineDeriv InnerProductSpace
open scoped Distributions Laplacian Topology InnerProductSpace

namespace Coelestis.Electromagnetism

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1

/-- Radius and center chart for the actual sphere. -/
noncomputable def groundedSphereChart (c : 𝔼) (R : ℝ) (n : 𝕊) : 𝔼 :=
  c + R • n.val

/-- Euclidean spherical area as an ambient measure. -/
noncomputable def groundedSphereArea (c : 𝔼) (R : ℝ) : Measure 𝔼 :=
  ENNReal.ofReal (R ^ 2) • Measure.map (groundedSphereChart c R) (volume : Measure 𝔼).toSphere

/-- Kelvin image potential extended by zero into the grounded conductor. -/
noncomputable def groundedSphereZeroExtension (c : 𝔼) (R q : ℝ) (y : 𝔼) : 𝔼 → ℝ :=
  {x : 𝔼 | R < dist x c}.indicator (groundedSpherePotential c R q y)

/-- Spherical charge density using the radial unit normal on the sphere. -/
noncomputable def groundedSphereSurfaceDensity (c : 𝔼) (R q : ℝ) (y x : 𝔼) : ℝ :=
  groundedImageSurfaceCharge (groundedSpherePotential c R q y) x (‖x - c‖⁻¹ • (x - c))

/-- The full-space test pairing contains the bulk source and the signed spherical charge. -/
theorem grounded_sphere_zero_extension_pairing (c : 𝔼) (R q : ℝ) (y : 𝔼)
    (hR : 0 < R) (hy : R < dist y c) (φ : 𝓓((⊤ : Opens 𝔼), ℝ)) :
    let U := groundedSphereZeroExtension c R q y
    let σ := groundedSphereSurfaceDensity c R q y
    Integrable (fun x => U x * Δ (φ : 𝔼 → ℝ) x) ∧
    Integrable (fun x => σ x * φ x) (groundedSphereArea c R) ∧
    (∫ x, U x * Δ (φ : 𝔼 → ℝ) x) =
      -4 * Real.pi * q * φ y -
        4 * Real.pi * (∫ x, σ x * φ x ∂groundedSphereArea c R) := by
  sorry

/-- The ambient distributional Laplacian is the point source plus the surface charge. -/
theorem grounded_sphere_zero_extension_poisson_distribution (c : 𝔼) (R q : ℝ) (y : 𝔼)
    (hR : 0 < R) (hy : R < dist y c) :
    let Ω : Opens 𝔼 := ⊤
    LineDeriv.laplacianCLM ℝ 𝔼 𝓓'(Ω, ℝ)
      (Distribution.ofFun Ω (groundedSphereZeroExtension c R q y) volume ⊤) =
      (-4 * Real.pi * q) • (Distribution.delta y : 𝓓'(Ω, ℝ)) -
      (4 * Real.pi) • Distribution.ofFun Ω (groundedSphereSurfaceDensity c R q y)
        (groundedSphereArea c R) ⊤ := by
  sorry

end Coelestis.Electromagnetism
