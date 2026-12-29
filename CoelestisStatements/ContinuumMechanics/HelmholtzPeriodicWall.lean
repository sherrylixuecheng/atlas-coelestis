import CoelestisStatements.ContinuumMechanics.HelmholtzKelvinStokes

/-!
# FL-07 · Equal vortex strength for disk caps connected by a periodic wall

Two separately parametrized unit disk patches are connected by a C² side
wall whose angular parameter ranges from zero to 2π. The two wall edges
at those angles have the same positions. The curl of the C¹ velocity is
tangent to the wall, expressed by a zero signed wall flux density. Both
cap boundaries match the end circles in the same increasing angular
orientation.

Rectangle Stokes gives equality of the end circulations. The seam
integrands agree by differentiating the matching edge curves on the
interior of the axial interval. Disk Stokes gives the flux of each cap
as circulation. The cap and wall tangents agree along the respective
matched boundary curves by differentiating their positional equality.
Endpoint changes do not affect the line integrals.

This result uses only the separate surface parametrizations and the
periodic seam. No solid tube extension, injectivity or seam tangency is
needed. Time evolution of these surfaces is a separate question.

Catalogue parent: FL-07. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Coelestis.Plasma MeasureTheory Set Filter
open scoped Matrix Topology

local notation "R3" => (Fin 3 → ℝ)

/-- Pullback of the signed curl flux density to a surface parameter plane. -/
noncomputable def vortexWallFluxDensity (u : R3 → R3) (S : ℝ × ℝ → R3)
    (p : ℝ × ℝ) : ℝ :=
  (materialFluxFrame (cartesianCurl (patchDeformationMatrix (fderiv ℝ u (S p))))
    (fderiv ℝ S p (1, 0)) (fderiv ℝ S p (0, 1))).det

/-- Circulation in the direction of increasing angle at an axial label. -/
noncomputable def vortexWallCirculation (u : R3 → R3) (S : ℝ × ℝ → R3) (s : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), u (S (s, θ)) ⬝ᵥ fderiv ℝ S (s, θ) (0, 1)

/-- Curl flux through an independently parametrized unit disk with its
increasing-angle boundary orientation. -/
noncomputable def vortexDiskFlux (u : R3 → R3) (P : ℝ × ℝ → R3) : ℝ :=
  ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
    vortexWallFluxDensity u (polarPatch P) (r, θ)

/-- The periodic seam contributes no net circulation to the rectangle
boundary. If the wall has zero curl flux, the two end circulations agree. -/
theorem periodic_vortex_wall_circulation_eq (u : R3 → R3) (hu : ContDiff ℝ 1 u)
    (S : ℝ × ℝ → R3) (hS : ContDiff ℝ 2 S) (s₀ s₁ : ℝ) (hOrder : s₀ ≤ s₁)
    (hSeam : ∀ s ∈ Icc s₀ s₁, S (s, 0) = S (s, 2 * Real.pi))
    (hWall : ∀ s ∈ Icc s₀ s₁, ∀ θ ∈ Icc 0 (2 * Real.pi),
      vortexWallFluxDensity u S (s, θ) = 0) :
    vortexWallCirculation u S s₀ = vortexWallCirculation u S s₁ := by
  sorry

/-- The fluxes through two independent disk caps agree when they match
the oriented end circles of a periodic wall tangent to the curl. -/
theorem helmholtz_periodic_wall_disk_flux_eq (u : R3 → R3) (hu : ContDiff ℝ 1 u)
    (S P₀ P₁ : ℝ × ℝ → R3) (hS : ContDiff ℝ 2 S)
    (hP₀ : ContDiff ℝ 2 P₀) (hP₁ : ContDiff ℝ 2 P₁)
    (s₀ s₁ : ℝ) (hOrder : s₀ ≤ s₁)
    (hSeam : ∀ s ∈ Icc s₀ s₁, S (s, 0) = S (s, 2 * Real.pi))
    (hWall : ∀ s ∈ Icc s₀ s₁, ∀ θ ∈ Icc 0 (2 * Real.pi),
      vortexWallFluxDensity u S (s, θ) = 0)
    (hCap₀ : ∀ θ ∈ Icc 0 (2 * Real.pi), polarPatch P₀ (1, θ) = S (s₀, θ))
    (hCap₁ : ∀ θ ∈ Icc 0 (2 * Real.pi), polarPatch P₁ (1, θ) = S (s₁, θ)) :
    vortexDiskFlux u P₀ = vortexDiskFlux u P₁ := by
  sorry

end Coelestis.ContinuumMechanics
