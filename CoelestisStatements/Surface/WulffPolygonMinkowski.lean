import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# SF-09 · Wulff inequality for convex polygons with a finite set of facet normals

**Theory.** Wulff construction in the plane, polygonal (crystalline) version. Fix finitely many edge
directions `dᵢ = (cos φᵢ, sin φᵢ)` with `φ₀ < φ₁ < ⋯ < φₘ₋₁`, consecutive gaps (including the
wrap-around gap `φ₀ + 2π − φₘ₋₁`) in `(0, π)`. A convex polygon traversed counterclockwise with
outward normals among `nᵢ = (sin φᵢ, −cos φᵢ)` has edge vectors `xᵢ dᵢ` with `xᵢ ≥ 0` and
`∑ xᵢ dᵢ = 0`; a zero length means that normal is absent. Let `W` be a second closed polygon with
edge vectors `yᵢ dᵢ` and positive area. Its support numbers are `γᵢ = ⟨wᵢ, nᵢ⟩ = wᵢ × dᵢ`, where
`wᵢ` is the start vertex of edge `i`. The crystalline energy of the competitor is `E = ∑ γᵢ xᵢ`.

**Results.**
* `wulffPolyShoelace_eq_mixed`: for a closed edge list the shoelace sum `∑ vₖ × vₖ₊₁` (twice the
  area) equals `∑_{i<j} xᵢ xⱼ (dᵢ × dⱼ)`.
* `wulffPolyEnergy_eq_mixed`: for closed `x` and `y`, the energy is the mixed form
  `∑_{i<j} xᵢ yⱼ (dᵢ × dⱼ)`, so it is twice the mixed area of the competitor and `W`.
* `wulff_polygon_minkowski`: Minkowski's mixed-area inequality `A(P,W)² ≥ A(P) A(W)` for every pair
  of closed (formal) polygons with these edge directions, `A(W) > 0`.
* `wulff_polygon_energy_sq`: `E² ≥ 4 A(P) A(W)`, the Wulff inequality.
* `wulff_polygon_minimizes`: for competitors of equal area, with `xᵢ ≥ 0` and `γᵢ ≥ 0`, the energy of
  `W` (measured with its own support numbers) does not exceed that of the competitor.

Every convex polygon is covered: if its normals are not all in the list, insert the missing
directions (gaps only shrink) with `yᵢ = 0`; `W` is unchanged and its support number there is the
crystalline extension `h_W(n)`.

**Not covered.** Non-convex competitors (the convex-hull reduction), the equality case
(homothety), identification of `W` with `{x : ⟨x, nᵢ⟩ ≤ γᵢ}` for prescribed `γᵢ`, convex bodies with
curved boundary, and dimension three.

**Proof sketch.** Area is the quadratic form `Q(x) = ∑_{i<j} xᵢ xⱼ (dᵢ × dⱼ)` on closed length
vectors. Cutting a corner `k` with `φₖ₊₁ − φₖ₋₁ < π` writes `dₖ = α dₖ₋₁ + β dₖ₊₁` with
`α, β ≥ 0` and gives `Q_m(x) = Q_{m−1}(x') − c xₖ²`, `c = αβ sin(φₖ₊₁ − φₖ₋₁) ≥ 0`, with the same
correction for the bilinear form. A short algebraic lemma shows that the reverse Cauchy–Schwarz
inequality survives subtracting such a rank-one term. For `m ≥ 5` an interior corner can always be
cut; for `m = 4` either a corner can be cut after a cyclic relabelling, or the directions form a
parallelogram, checked directly; `m = 3` is one-dimensional.

Catalogue: SF-09 (remaining gap "general polygon competitors").

Statement file: proofs are `sorry`; see `Coelestis/Surface/WulffPolygonMinkowski.lean`.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

/-- Unit edge direction at angle `φ`. An edge traversed counterclockwise in this direction has
outward normal `(sin φ, -cos φ)`. -/
noncomputable def wulffPolyDir (φ : ℝ) : ℝ × ℝ := (cos φ, sin φ)

/-- Planar cross product `u × v`. -/
def wulffPolyCross (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- Entries `(φᵢ, xᵢ, yᵢ)`: sum of the edge vectors `xᵢ dᵢ`. -/
noncomputable def wulffPolyXSum (T : List (ℝ × ℝ × ℝ)) : ℝ × ℝ :=
  (T.map fun t => t.2.1 • wulffPolyDir t.1).sum

/-- Sum of the edge vectors `yᵢ dᵢ`. -/
noncomputable def wulffPolyYSum (T : List (ℝ × ℝ × ℝ)) : ℝ × ℝ :=
  (T.map fun t => t.2.2 • wulffPolyDir t.1).sum

/-- The form `∑_{i<j} xᵢ yⱼ (dᵢ × dⱼ)`. -/
noncomputable def wulffPolyMixed : List (ℝ × ℝ × ℝ) → ℝ
  | [] => 0
  | t :: T => t.2.1 * wulffPolyCross (wulffPolyDir t.1) (wulffPolyYSum T) + wulffPolyMixed T

/-- Use the `x` lengths in both slots. -/
def wulffPolyDiagX (T : List (ℝ × ℝ × ℝ)) : List (ℝ × ℝ × ℝ) :=
  T.map fun t => (t.1, t.2.1, t.2.1)

/-- Use the `y` lengths in both slots. -/
def wulffPolyDiagY (T : List (ℝ × ℝ × ℝ)) : List (ℝ × ℝ × ℝ) :=
  T.map fun t => (t.1, t.2.2, t.2.2)

/-- Exchange the two length slots. -/
def wulffPolySwap (T : List (ℝ × ℝ × ℝ)) : List (ℝ × ℝ × ℝ) :=
  T.map fun t => (t.1, t.2.2, t.2.1)

/-- Consecutive angles increase by a gap in `(0, π)`. -/
def WulffPolyGaps : List ℝ → Prop
  | a :: b :: l => (a < b ∧ b - a < π) ∧ WulffPolyGaps (b :: l)
  | _ => True

/-- Last entry of `a :: l`. -/
def wulffPolyLast : ℝ → List ℝ → ℝ
  | a, [] => a
  | _, b :: l => wulffPolyLast b l

/-- Admissible facet angles: increasing with gaps in `(0, π)`, and total span in `(π, 2π)`, so the
wrap-around gap is also in `(0, π)`. -/
def WulffPolyAngles : List ℝ → Prop
  | [] => False
  | a :: l => WulffPolyGaps (a :: l) ∧ π < wulffPolyLast a l - a ∧ wulffPolyLast a l - a < 2 * π

/-- Edge vectors `xᵢ dᵢ` of the competitor polygon. -/
noncomputable def wulffPolyEdgesX (T : List (ℝ × ℝ × ℝ)) : List (ℝ × ℝ) :=
  T.map fun t => t.2.1 • wulffPolyDir t.1

/-- Edge vectors `yᵢ dᵢ` of the Wulff polygon. -/
noncomputable def wulffPolyEdgesY (T : List (ℝ × ℝ × ℝ)) : List (ℝ × ℝ) :=
  T.map fun t => t.2.2 • wulffPolyDir t.1

/-- Shoelace sum `∑ₖ vₖ × vₖ₊₁` of the polygon with first vertex `v` and successive edge vectors;
for a closed edge list it is twice the enclosed signed area. -/
def wulffPolyShoelace : ℝ × ℝ → List (ℝ × ℝ) → ℝ
  | _, [] => 0
  | v, e :: E => wulffPolyCross v (v + e) + wulffPolyShoelace (v + e) E

/-- Support numbers `γᵢ = wᵢ × dᵢ = ⟨wᵢ, nᵢ⟩` of the Wulff polygon with first vertex `w` and edge
vectors `yᵢ dᵢ`, where `wᵢ` is the start vertex of edge `i`. -/
noncomputable def wulffPolySupport : ℝ × ℝ → List (ℝ × ℝ × ℝ) → List ℝ
  | _, [] => []
  | w, t :: T => wulffPolyCross w (wulffPolyDir t.1) :: wulffPolySupport (w + t.2.2 • wulffPolyDir t.1) T

/-- Crystalline energy `∑ γᵢ xᵢ` of the competitor with edge lengths `xᵢ`. -/
noncomputable def wulffPolyEnergy (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) : ℝ :=
  (List.zipWith (· * ·) (wulffPolySupport w T) (T.map fun t => t.2.1)).sum

/-- **Minkowski's mixed-area inequality for polygons with common edge directions.** For two closed
edge-length vectors `x`, `y` on admissible directions with `Q(y) > 0`, the forms
`Q(x) = ∑_{i<j} xᵢxⱼ(dᵢ×dⱼ)`, `Q(y)` and `B(x,y) = ∑_{i<j} xᵢyⱼ(dᵢ×dⱼ)` satisfy
`Q(x) Q(y) ≤ B(x,y)²`. No sign condition on the lengths is needed. -/
theorem wulff_polygon_minkowski (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hX : wulffPolyXSum T = 0)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyMixed (wulffPolyDiagY T)) :
    wulffPolyMixed (wulffPolyDiagX T) * wulffPolyMixed (wulffPolyDiagY T) ≤
      wulffPolyMixed T ^ 2 := by
  sorry

/-- For a closed edge list the shoelace sum (twice the area) equals the diagonal form `Q(x)`. -/
theorem wulffPolyShoelace_eq_mixed (v : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hX : wulffPolyXSum T = 0) :
    wulffPolyShoelace v (wulffPolyEdgesX T) = wulffPolyMixed (wulffPolyDiagX T) := by
  sorry

/-- For closed `x` and `y` the crystalline energy `∑ γᵢ xᵢ` equals the mixed form
`B(x,y) = ∑_{i<j} xᵢyⱼ(dᵢ×dⱼ)`, twice the mixed area. -/
theorem wulffPolyEnergy_eq_mixed (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hX : wulffPolyXSum T = 0) (hY : wulffPolyYSum T = 0) :
    wulffPolyEnergy w T = wulffPolyMixed T := by
  sorry

/-- **Wulff inequality for polygons.** With `2A(P)` and `2A(W)` the shoelace sums of the competitor
and of the Wulff polygon, `(2A(P)) (2A(W)) ≤ E²`, i.e. `E² ≥ 4 A(P) A(W)`. -/
theorem wulff_polygon_energy_sq (v v' w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hX : wulffPolyXSum T = 0)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace v' (wulffPolyEdgesY T)) :
    wulffPolyShoelace v (wulffPolyEdgesX T) * wulffPolyShoelace v' (wulffPolyEdgesY T) ≤
      wulffPolyEnergy w T ^ 2 := by
  sorry

/-- **Wulff minimality among convex polygons of equal area.** If the competitor has nonnegative
edge lengths, the support numbers of `W` are nonnegative and both polygons have the same area,
then the energy of `W` with its own support numbers does not exceed the competitor's energy. -/
theorem wulff_polygon_minimizes (v v' w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hX : wulffPolyXSum T = 0)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace v' (wulffPolyEdgesY T))
    (hArea : wulffPolyShoelace v (wulffPolyEdgesX T) = wulffPolyShoelace v' (wulffPolyEdgesY T))
    (hx : ∀ t ∈ T, 0 ≤ t.2.1) (hγ : ∀ g ∈ wulffPolySupport w T, 0 ≤ g) :
    wulffPolyEnergy w (wulffPolyDiagY T) ≤ wulffPolyEnergy w T := by
  sorry

end Coelestis.Surface
