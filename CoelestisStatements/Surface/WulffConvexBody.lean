import CoelestisStatements.Surface.WulffConvexHull
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# SF-09 · Wulff inequality for a general Wulff shape against polygonal competitors

**Theory.** Planar Wulff inequality with a general (not necessarily polygonal) Wulff shape. Let
`W ⊆ ℝ²` be bounded with `0` in its interior (a compact convex body containing the origin in its
interior is the intended case; neither compactness nor convexity is used). Its support function is
`h_W(ψ) = sup_{p ∈ W} ⟨p, n(ψ)⟩` at the outward normal `n(ψ) = (sin ψ, −cos ψ)` of an edge in
direction `(cos ψ, sin ψ)` (`wulffSetSupport`). The surface tension is `γ = h_W`. A competitor is a
closed polygonal walk `L = [(ψₖ, ℓₖ)]`, `ℓₖ ≥ 0`, arbitrary edge directions; its energy is
`E_W(L) = ∑ ℓₖ h_W(n(ψₖ))` (`wulffWalkSetEnergy`) and its signed area is half the shoelace sum.

**Area of `W`.** The area used here is the *outer polygonal area* `wulffOuterArea W`: the infimum
of the areas (half shoelace sums) of the convex polygons with admissible edge directions,
nonnegative edge lengths and positive area whose vertex hull contains `W`. It is defined without
any hypothesis on `W`. For a compact convex `W` it equals the Lebesgue measure of `W`; that
identification (Lebesgue measure of a convex polygon equals its shoelace area, plus outer
approximation of a convex body by circumscribed polygons) is **not** proved here, and only the
inequality `volume W ≤ wulffOuterArea W` would be needed to restate the result with `volume`.

**Results.**
* `wulff_body_circumscribed`: for every finite list of edge directions there is a circumscribed
  convex polygon `W' ⊇ W` (admissible directions containing those of `L`, positive area) whose
  support function agrees with `h_W` at every edge normal of `L`.
* `wulff_body_energy_sq`: the Wulff inequality `(2A(L)) · (2 · wulffOuterArea W) ≤ E_W(L)²`,
  i.e. `E_W(L)² ≥ 4 · area(W) · A(L)` with the outer polygonal area of `W`.
* `wulff_body_volume_energy_sq_of_polygon_area` (bridge form, not a replacement): the same
  inequality with the Lebesgue measure of `W`, under the explicit hypothesis `hPoly` that every
  admissible convex polygon has Lebesgue measure at most its shoelace area. `hPoly` is a statement
  about polygons only (it does not mention `W`); it is the one bridge still owed.

**Assumptions.** `W` bounded with `0 ∈ interior W`; walk lengths `ℓₖ ≥ 0`, walk closed. Signed
shoelace area, so non-convex and self-intersecting walks are allowed.

**Not covered.** `volume W = wulffOuterArea W` (see above); curved competitors; equality case for
non-polygonal `W`; dimension three.

**Proof sketch.** Reduce every edge angle of `L` modulo `2π` into `[0, 2π)`, add `0, π/2, π, 3π/2`
and sort: consecutive gaps are `< π`, the span is in `[3π/2, 2π)`, so the list is admissible.
Prescribe the tensions `γᵢ = h_W(φᵢ) > 0` (positive because a small ball around `0` lies in `W`).
`wulff_tension_convexHull` gives a convex polygon `W'` with `{p : ⟨p, nᵢ⟩ ≤ γᵢ} = hull` of its
vertices; `W ⊆ W'` by definition of the supremum, so `h_W ≤ h_{W'}`, and at a facet direction
`h_{W'}(φᵢ) ≤ γᵢ = h_W(φᵢ)`. Hence `E_{W'}(L) = E_W(L)`, and `wulff_halfplane_walk_energy_sq` for
`(L, W')` gives `(2A(L)) (2A(W')) ≤ E_W(L)²`; finally `wulffOuterArea W ≤ A(W')`.

Catalogue: SF-09 (unnumbered `wulff_body_circumscribed`, `wulff_body_energy_sq`; the conditional bridge form is an unnumbered helper).

Statement file: proofs are `sorry`; see `Coelestis/Surface/WulffConvexBody.lean`.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

/-- Outer polygonal area of `S`: the infimum of the areas `(shoelace sum)/2` of convex closed
polygons (admissible edge directions, lengths `≥ 0`, positive area) whose vertex hull contains `S`. -/
noncomputable def wulffOuterArea (S : Set (ℝ × ℝ)) : ℝ :=
  sInf {a | ∃ (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)), WulffPolyAngles (T.map Prod.fst) ∧
    (∀ t ∈ T, 0 ≤ t.2.2) ∧ wulffPolyYSum T = 0 ∧ 0 < wulffPolyShoelace w (wulffPolyEdgesY T) ∧
    S ⊆ convexHull ℝ {u | u ∈ wulffPolyVerts w T} ∧
    a = wulffPolyShoelace w (wulffPolyEdgesY T) / 2}

/-! ### Main theorems -/

/-- **Circumscribed polygon with the same support numbers.** For a bounded `W` with `0` in its
interior and any finite list of edges `L`, there is a convex closed polygon with admissible
directions and positive area whose vertex hull contains `W` and whose support function equals
`h_W` at the direction of every edge of `L`. -/
theorem wulff_body_circumscribed (W : Set (ℝ × ℝ)) (hW : Bornology.IsBounded W)
    (h0 : (0 : ℝ × ℝ) ∈ interior W) (L : List (ℝ × ℝ)) :
    ∃ (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)), WulffPolyAngles (T.map Prod.fst) ∧
      (∀ t ∈ T, 0 ≤ t.2.2) ∧ wulffPolyYSum T = 0 ∧ 0 < wulffPolyShoelace w (wulffPolyEdgesY T) ∧
      W ⊆ convexHull ℝ {u | u ∈ wulffPolyVerts w T} ∧
      ∀ e ∈ L, wulffSetSupport (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) e.1 =
        wulffSetSupport W e.1 := by
  sorry

/-- **Wulff inequality for a general Wulff shape.** For a bounded `W` with `0` in its interior and
every closed polygonal walk `L` with nonnegative lengths and arbitrary edge directions,
`(2A(L)) · (2 · wulffOuterArea W) ≤ E_W(L)²`, where `E_W(L) = ∑ ℓₖ h_W(n(ψₖ))` and `h_W` is the
support function (set supremum) of `W`. -/
theorem wulff_body_energy_sq (W : Set (ℝ × ℝ)) (hW : Bornology.IsBounded W)
    (h0 : (0 : ℝ × ℝ) ∈ interior W) (v : ℝ × ℝ) (L : List (ℝ × ℝ))
    (hL : ∀ e ∈ L, 0 ≤ e.2) (hclosed : wulffWalkSum L = 0) :
    wulffPolyShoelace v (wulffWalkEdges L) * (2 * wulffOuterArea W) ≤
      wulffWalkSetEnergy W L ^ 2 := by
  sorry

/-- **Bridge to Lebesgue measure (conditional).** If every admissible convex closed polygon of
positive area has Lebesgue measure at most its shoelace area (`hPoly`, a fact about polygons only,
not proved here), then the Wulff inequality holds with the Lebesgue measure of `W`:
`(2A(L)) · (2 · |W|) ≤ E_W(L)²`. -/
theorem wulff_body_volume_energy_sq_of_polygon_area
    (hPoly : ∀ (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)), WulffPolyAngles (T.map Prod.fst) →
      (∀ t ∈ T, 0 ≤ t.2.2) → wulffPolyYSum T = 0 → 0 < wulffPolyShoelace w (wulffPolyEdgesY T) →
      MeasureTheory.volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) ≤
        ENNReal.ofReal (wulffPolyShoelace w (wulffPolyEdgesY T) / 2))
    (W : Set (ℝ × ℝ)) (hW : Bornology.IsBounded W)
    (h0 : (0 : ℝ × ℝ) ∈ interior W) (v : ℝ × ℝ) (L : List (ℝ × ℝ))
    (hL : ∀ e ∈ L, 0 ≤ e.2) (hclosed : wulffWalkSum L = 0) :
    wulffPolyShoelace v (wulffWalkEdges L) * (2 * (MeasureTheory.volume W).toReal) ≤
      wulffWalkSetEnergy W L ^ 2 := by
  sorry

end Coelestis.Surface
