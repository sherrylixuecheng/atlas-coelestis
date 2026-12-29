import CoelestisStatements.Surface.WulffPolygonMinkowski

/-!
# SF-09 · Wulff shape for prescribed facet tensions (planar, crystalline)

**Theory.** Wulff construction for a crystalline surface energy in the plane. Fix admissible facet
angles `φ₀ < ⋯ < φₘ₋₁` (as in `WulffPolyAngles`: consecutive gaps, including the wrap-around gap,
in `(0, π)`), with edge directions `dᵢ = (cos φᵢ, sin φᵢ)` and outward normals
`nᵢ = (sin φᵢ, −cos φᵢ)`, so `⟨p, nᵢ⟩ = p × dᵢ`. Prescribe tensions `γᵢ > 0`. The Wulff set is
`W = {p : ⟨p, nᵢ⟩ ≤ γᵢ for all i}`.

**Results.**
* `wulff_tension_shape`: `W` is convex, bounded and contains `0` in its interior, and there is a
  closed polygon (edge lengths `yᵢ ≥ 0` on the same directions, start vertex `w`, positive area)
  whose support numbers `hᵢ` (as in `wulffPolySupport`) satisfy `0 ≤ hᵢ ≤ γᵢ`, `hᵢ = γᵢ` on every
  facet of positive length, and `W = {p : ⟨p, nᵢ⟩ ≤ hᵢ for all i}`: the inactive constraints are
  redundant.
* `wulff_tension_minimizes`: such a polygon minimizes the crystalline energy `∑ γᵢ xᵢ` among convex
  polygons `xᵢ ≥ 0` with the same normals and the same area.

**Not covered.** That the polygon's region (convex hull of its vertices) equals `W` and that each
`hᵢ` is attained on `W` (this needs the vertex-containment form of polygon convexity); the equality
case; non-convex competitors; curved bodies; dimension three.

**Proof sketch.** Strong induction on the number of facets. With local slack
`sᵢ = γᵢ₋₁ sin(φᵢ₊₁−φᵢ) + γᵢ₊₁ sin(φᵢ−φᵢ₋₁) − γᵢ sin(φᵢ₊₁−φᵢ₋₁)`, if every `sᵢ ≥ 0` the polygon
with vertices `vᵢ = line i ∩ line i+1` has edge lengths `sᵢ / (sin · sin) ≥ 0` and support numbers
`γ`. If some `sᵢ < 0` then `φᵢ₊₁ − φᵢ₋₁ < π`, facet `i` is dropped (the angles stay admissible),
and it is reinserted with length zero: its support number is a nonnegative combination of its
neighbours' and lies strictly below `γᵢ`. Wrap-around facets are moved inside by cyclic
relabelling. Minimality: `∑ γ x ≥ ∑ h x ≥ ∑ h y ≥ ∑ γ y` by SF-09.3.

Catalogue: SF-09 (proposed SF-09.4, SF-09.5).

Statement file: proofs are `sorry`; see `Coelestis/Surface/WulffTensionShape.lean`.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

/-- The Wulff set `{p : ⟨p, nᵢ⟩ ≤ γᵢ}` for entries `(φᵢ, γᵢ)`; `⟨p, nᵢ⟩ = p × dᵢ`. -/
noncomputable def wulffTensionSet (G : List (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p | ∀ g ∈ G, wulffPolyCross p (wulffPolyDir g.1) ≤ g.2}

/-- Entries `(φᵢ, γᵢ, yᵢ)` and competitor lengths `xᵢ` give the entries `(φᵢ, xᵢ, yᵢ)`. -/
def wulffTensionPair (K : List (ℝ × ℝ × ℝ)) (X : List ℝ) : List (ℝ × ℝ × ℝ) :=
  List.zipWith (fun k x => (k.1, x, k.2.2)) K X

/-- Crystalline energy `∑ γᵢ xᵢ` with the tensions `γᵢ` stored in `K`. -/
def wulffTensionEnergy (K : List (ℝ × ℝ × ℝ)) (X : List ℝ) : ℝ :=
  (List.zipWith (fun k x => k.2.1 * x) K X).sum

/-- **Wulff shape for prescribed tensions.** For admissible facet angles and tensions `γᵢ > 0`,
the Wulff set `W = {p : ⟨p, nᵢ⟩ ≤ γᵢ}` is convex, bounded, with `0` in its interior, and there is a
closed polygon with nonnegative edge lengths on the same directions and positive area whose support
numbers `hᵢ` satisfy `0 ≤ hᵢ ≤ γᵢ`, `hᵢ = γᵢ` on facets of positive length, and
`W = {p : ⟨p, nᵢ⟩ ≤ hᵢ}`. -/
theorem wulff_tension_shape (G : List (ℝ × ℝ)) (hA : WulffPolyAngles (G.map Prod.fst))
    (hγ : ∀ g ∈ G, 0 < g.2) :
    Convex ℝ (wulffTensionSet G) ∧ Bornology.IsBounded (wulffTensionSet G) ∧
      (0 : ℝ × ℝ) ∈ interior (wulffTensionSet G) ∧
      ∃ (w : ℝ × ℝ) (K : List (ℝ × ℝ × ℝ)),
        K.map (fun k => (k.1, k.2.1)) = G ∧ (∀ k ∈ K, 0 ≤ k.2.2) ∧ wulffPolyYSum K = 0 ∧
        0 < wulffPolyShoelace w (wulffPolyEdgesY K) ∧
        List.Forall₂ (fun h k => 0 ≤ h ∧ h ≤ k.2.1 ∧ (0 < k.2.2 → h = k.2.1))
          (wulffPolySupport w K) K ∧
        ∀ p : ℝ × ℝ, p ∈ wulffTensionSet G ↔
          List.Forall₂ (fun h k => wulffPolyCross p (wulffPolyDir k.1) ≤ h)
            (wulffPolySupport w K) K := by
  sorry

/-- **The Wulff polygon minimizes the crystalline energy for its tensions.** Let `K` list
`(φᵢ, γᵢ, yᵢ)` for a closed polygon `W` of positive area whose support numbers `hᵢ` satisfy
`0 ≤ hᵢ ≤ γᵢ` with equality on facets of positive length (as produced by `wulff_tension_shape`).
Every convex polygon with edge lengths `xᵢ ≥ 0` on the same directions and the same area has
crystalline energy `∑ γᵢ xᵢ` at least `∑ γᵢ yᵢ`. -/
theorem wulff_tension_minimizes (v w : ℝ × ℝ) (K : List (ℝ × ℝ × ℝ)) (X : List ℝ)
    (hA : WulffPolyAngles (K.map Prod.fst)) (hlen : X.length = K.length)
    (hY : wulffPolyYSum K = 0) (hX : wulffPolyXSum (wulffTensionPair K X) = 0)
    (hW : 0 < wulffPolyShoelace w (wulffPolyEdgesY K))
    (hArea : wulffPolyShoelace v (wulffPolyEdgesX (wulffTensionPair K X)) =
      wulffPolyShoelace w (wulffPolyEdgesY K))
    (hx : ∀ x ∈ X, 0 ≤ x)
    (hK : List.Forall₂ (fun h k => 0 ≤ h ∧ h ≤ k.2.1 ∧ (0 < k.2.2 → h = k.2.1))
      (wulffPolySupport w K) K) :
    wulffTensionEnergy K (K.map fun k => k.2.2) ≤ wulffTensionEnergy K X := by
  sorry

end Coelestis.Surface
