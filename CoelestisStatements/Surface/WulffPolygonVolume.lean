import CoelestisStatements.Surface.WulffConvexBody
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# SF-09 · Lebesgue area of a convex polygon and the Lebesgue-area Wulff inequality

**Theory.** Planar Wulff inequality with a general Wulff shape `W` (as in `Surface.WulffConvexBody`),
now with the Lebesgue measure of `W` as its area. The missing input of round 7 is a fact about
polygons only: an admissible convex closed polygon (facet angles as in `WulffPolyAngles`, edge
lengths `yᵢ ≥ 0`, `∑ yᵢdᵢ = 0`, positive shoelace sum) has Lebesgue measure, taken on the convex hull
of its vertices, at most half its shoelace sum.

**Results.**
* `wulff_polygon_volume_le`: `volume (convexHull {vertices}) ≤ shoelace/2` for every admissible
  convex closed polygon of positive area (the hypothesis `hPoly` of
  `wulff_body_volume_energy_sq_of_polygon_area`).
* `wulff_body_volume_energy_sq`: for bounded `W` with `0 ∈ interior W` and every closed polygonal
  walk `L` with `ℓₖ ≥ 0`, `(2A(L)) · (2 · |W|) ≤ E_W(L)²`, where `|W| = (volume W).toReal`,
  `E_W(L) = ∑ ℓₖ h_W(n(ψₖ))` and `h_W` is the set-supremum support function. That is
  `E_W(L)² ≥ 4 · |W| · A(L)` with Lebesgue measure.

**Assumptions.** As in `Surface.WulffConvexBody`: `W` bounded with `0 ∈ interior W` (compactness,
convexity and measurability of `W` are not used); walk closed, `ℓₖ ≥ 0`.

**Not covered.** Equality `volume (polygon) = shoelace/2` (only `≤` is proved and needed); the
identity `volume W = wulffOuterArea W`; equality case for non-polygonal `W`; curved competitors;
dimension three.

**Proof sketch.** By `wulff_halfplanes_eq_convexHull` the hull is the set of points in every edge
half-plane. Fan from the first vertex `a`: for `p` in the hull, `f(v) = (v − a) × (p − a)` is
`> 0` at the end of the first edge of positive length (unless `p` lies on that edge's line, a
null set) and `0` at the last vertex `a`; at the last vertex `vₖ` with `f(vₖ) > 0`,
`f(vₖ₊₁) ≤ 0`, and the edge half-plane gives `(vₖ₊₁ − vₖ) × (p − vₖ) ≥ 0`; these three numbers are
the (unnormalised) barycentric coordinates of `p` in the triangle `(a, vₖ, vₖ₊₁)`, whose cross
product is their sum, hence positive. A triangle is the image of the unit triangle under a linear
map of determinant `(b − a) × (c − a)` (`addHaar_image_linearMap`); the unit triangle lies in
`regionBetween (−ε) (1 − s + ε)` over `[0, 1]`, of area `1/2 + 2ε`. Each fan cross product is
`yₖ (⟨vₖ, nₖ⟩ − ⟨a, nₖ⟩) ≥ 0`, and their sum is the shoelace sum minus `a × ∑ yᵢdᵢ = 0`.

Catalogue: SF-09 (unnumbered `wulff_polygon_volume_le`, SF-09.12).

Statement file: proofs are `sorry`; see `Coelestis/Surface/WulffPolygonVolume.lean`.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

/-- **Lebesgue area of an admissible convex polygon.** The convex hull of the vertices of an
admissible convex closed polygon with `yᵢ ≥ 0` and positive shoelace sum has Lebesgue measure at
most half the shoelace sum. -/
theorem wulff_polygon_volume_le (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hpos : 0 < wulffPolyShoelace w (wulffPolyEdgesY T)) :
    MeasureTheory.volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) ≤
      ENNReal.ofReal (wulffPolyShoelace w (wulffPolyEdgesY T) / 2) := by
  sorry

/-- **Wulff inequality with the Lebesgue area of a general Wulff shape.** For bounded `W` with `0`
in its interior and every closed polygonal walk `L` with nonnegative lengths and arbitrary edge
directions, `(2A(L)) · (2 · |W|) ≤ E_W(L)²`, `|W|` the Lebesgue measure of `W`. -/
theorem wulff_body_volume_energy_sq (W : Set (ℝ × ℝ)) (hW : Bornology.IsBounded W)
    (h0 : (0 : ℝ × ℝ) ∈ interior W) (v : ℝ × ℝ) (L : List (ℝ × ℝ))
    (hL : ∀ e ∈ L, 0 ≤ e.2) (hclosed : wulffWalkSum L = 0) :
    wulffPolyShoelace v (wulffWalkEdges L) * (2 * (MeasureTheory.volume W).toReal) ≤
      wulffWalkSetEnergy W L ^ 2 := by
  sorry


/-! Proof-only definitions of the proof file, mirrored verbatim (landing 2026-12-28) so that both
trees declare the same definitions. No theorem statement uses them. -/

section ProofOnlyMirror

open Real MeasureTheory

/-- Closed triangle `{a + s(b − a) + t(c − a) : s, t ≥ 0, s + t ≤ 1}`. -/
def wpvTri (a b c : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧ p - a = s • (b - a) + t • (c - a)}

/-- Fan of triangles `(a, vₖ, vₖ₊₁)` along the polygon with first vertex `v` and edge list `T`. -/
noncomputable def wpvFan (a : ℝ × ℝ) : ℝ × ℝ → List (ℝ × ℝ × ℝ) → Set (ℝ × ℝ)
  | _, [] => ∅
  | v, t :: T => wpvTri a v (v + t.2.2 • wulffPolyDir t.1) ∪
      wpvFan a (v + t.2.2 • wulffPolyDir t.1) T

/-- Sum of the fan cross products `∑ₖ (vₖ − a) × (vₖ₊₁ − a)`. -/
noncomputable def wpvFanSum (a : ℝ × ℝ) : ℝ × ℝ → List (ℝ × ℝ × ℝ) → ℝ
  | _, [] => 0
  | v, t :: T => wulffPolyCross (v - a) (v + t.2.2 • wulffPolyDir t.1 - a) +
      wpvFanSum a (v + t.2.2 • wulffPolyDir t.1) T

/-- `p` lies in every edge half-plane `⟨p, nᵢ⟩ ≤ γᵢ` of the polygon with first vertex `v`
(same form as `wulffPolyHalfPlanes`). -/
def wpvHalf (p v : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) : Prop :=
  ∀ (P Q : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ), T = P ++ t :: Q →
    wulffPolyCross p (wulffPolyDir t.1) ≤ wulffPolyCross (v + wulffPolyYSum P) (wulffPolyDir t.1)

/-- The closed unit triangle `{(s, t) : s, t ≥ 0, s + t ≤ 1}`. -/
def wpvUnit : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1}

end ProofOnlyMirror

end Coelestis.Surface
