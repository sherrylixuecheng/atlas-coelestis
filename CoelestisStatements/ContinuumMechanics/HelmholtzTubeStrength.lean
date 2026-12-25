import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# FL-62 (part of FL-07) · Helmholtz's third vortex theorem

Tube strength is the same at every cross-section.

A vortex tube is described by a parametrization `Φ : [s₀, s₁] × [0, 1]² → ℝ³`,
`(s, u, v) ↦ Φ (s, u, v)`, of a solid tube: `s` runs along the tube and, for fixed `s`,
`(u, v) ↦ Φ (s, u, v)` is a cross-section. The strength of the tube at `s` is the vorticity
flux through that cross-section,
`F(s) = ∬_{[0,1]²} ω(Φ) · (∂_uΦ × ∂_vΦ) du dv`.
If `ω` is divergence-free on the tube and the lateral boundary is made of vortex surfaces
(the vorticity is tangent to the faces `u ∈ {0, 1}` and `v ∈ {0, 1}`), then `F(s₀) = F(s₁)`.

Setting and assumptions (all explicit hypotheses of `helmholtz_vortex_tube_strength_eq`):
* `Φ` is `C²` on an open set `U` containing the parameter box; it need not be injective, and
  no orientation or nondegeneracy of `DΦ` is assumed.
* `ω` is `C¹` on an open set `V` containing the image of the box.
* `div ω = 0` at every point of the image of the box.
* The lateral faces are vortex surfaces: `ω(Φ) · (∂_sΦ × ∂_vΦ) = 0` on `u ∈ {0, 1}` and
  `ω(Φ) · (∂_sΦ × ∂_uΦ) = 0` on `v ∈ {0, 1}`.
The flux balance between the two caps is not assumed: it is derived.

Version: the finite, parametrized-tube version on a box in parameter space, with the
cross-section integral taken as the Lebesgue integral over the unit square `[0, 1]²` in
`Fin 2 → ℝ`. Coordinate `0` of the parameter is `s`, coordinates `1` and `2` are `u` and `v`.

Proof sketch: put `G = (ω(Φ) · (∂_uΦ × ∂_vΦ), ω(Φ) · (∂_vΦ × ∂_sΦ), ω(Φ) · (∂_sΦ × ∂_uΦ))`
(the Piola transform of `ω`). Expanding the derivatives, the second-derivative terms cancel by
symmetry of the second derivative of `Φ`, and the first-derivative terms sum to
`(div ω)(Φ) · det DΦ` (Piola identity). Hence `div G = 0` on the box, and the box divergence
theorem in parameter space leaves only the two cap fluxes, the lateral faces contributing zero.

Not covered: tubes whose cross-sections are not images of a square (e.g. annular tubes, or a
tube described by its boundary surface rather than a parametrization of the solid), piecewise
`C²` or merely Lipschitz parametrizations, and the existence of a vortex-tube parametrization
for a given vortex line bundle. Helmholtz's first statement is FL-47; the second belongs to FL-07.

Catalogue id: FL-62 (part of FL-07). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open MeasureTheory Set Matrix

/-- The parameter box `[s₀, s₁] × [0, 1] × [0, 1]` of a vortex tube. Coordinate `0` is the
axial parameter `s`; coordinates `1` and `2` are the cross-section parameters `u` and `v`. -/
def vortexTubeBox (s₀ s₁ : ℝ) : Set (Fin 3 → ℝ) :=
  Icc ![s₀, 0, 0] ![s₁, 1, 1]

/-- The partial derivative `∂_i Φ` of the tube parametrization at the parameter point `p`. -/
noncomputable def tubePartial (Φ : (Fin 3 → ℝ) → Fin 3 → ℝ) (i : Fin 3) (p : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  fderiv ℝ Φ p (Pi.single i 1)

/-- The divergence `∑ᵢ ∂ᵢ ωᵢ` of a vector field on `ℝ³` at `x`. -/
noncomputable def vectorFieldDivergence (ω : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i, fderiv ℝ ω x (Pi.single i 1) i

/-- The strength of the tube at axial parameter `s`: the flux of `ω` through the cross-section
`(u, v) ↦ Φ (s, u, v)` over the unit square, oriented by `∂_uΦ × ∂_vΦ`. -/
noncomputable def vortexTubeStrength (ω Φ : (Fin 3 → ℝ) → Fin 3 → ℝ) (s : ℝ) : ℝ :=
  ∫ y in Icc (0 : Fin 2 → ℝ) 1,
    ω (Φ (Fin.cons s y)) ⬝ᵥ
      (tubePartial Φ 1 (Fin.cons s y) ⨯₃ tubePartial Φ 2 (Fin.cons s y))

/-- **Helmholtz's third vortex theorem** (FL-62, part of FL-07). Let `Φ` be a `C²`
parametrization of a solid tube over the box `[s₀, s₁] × [0, 1]²` and `ω` a `C¹` vector
field, divergence-free on the tube, whose lateral faces `u ∈ {0, 1}` and `v ∈ {0, 1}` are
vortex surfaces. Then the vorticity flux through the cross-section `s = s₀` equals the flux
through `s = s₁`. -/
theorem helmholtz_vortex_tube_strength_eq
    (ω Φ : (Fin 3 → ℝ) → Fin 3 → ℝ) (s₀ s₁ : ℝ) (U V : Set (Fin 3 → ℝ))
    (hle : s₀ ≤ s₁) (hUopen : IsOpen U) (hBox : vortexTubeBox s₀ s₁ ⊆ U)
    (hΦ : ContDiffOn ℝ 2 Φ U) (hVopen : IsOpen V)
    (hImage : MapsTo Φ (vortexTubeBox s₀ s₁) V) (hω : ContDiffOn ℝ 1 ω V)
    (hDivFree : ∀ p ∈ vortexTubeBox s₀ s₁, vectorFieldDivergence ω (Φ p) = 0)
    (hSideU : ∀ p ∈ vortexTubeBox s₀ s₁, (p 1 = 0 ∨ p 1 = 1) →
      ω (Φ p) ⬝ᵥ (tubePartial Φ 0 p ⨯₃ tubePartial Φ 2 p) = 0)
    (hSideV : ∀ p ∈ vortexTubeBox s₀ s₁, (p 2 = 0 ∨ p 2 = 1) →
      ω (Φ p) ⬝ᵥ (tubePartial Φ 0 p ⨯₃ tubePartial Φ 1 p) = 0) :
    vortexTubeStrength ω Φ s₀ = vortexTubeStrength ω Φ s₁ := by
  sorry

end Coelestis.ContinuumMechanics
