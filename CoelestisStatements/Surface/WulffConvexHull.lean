import CoelestisStatements.Surface.WulffGeneralWalk
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# SF-09 · The Wulff polygon is the half-plane intersection; set-supremum support function

**Theory.** Planar crystalline Wulff construction, as in `Surface.WulffGeneralWalk`: admissible facet
directions `dᵢ = (cos φᵢ, sin φᵢ)` and a convex closed Wulff polygon with first vertex `w`, edge
lengths `yᵢ ≥ 0`, vertices `vᵢ = w + ∑_{k<i} yₖdₖ` and support numbers `γᵢ = vᵢ × dᵢ = ⟨vᵢ, nᵢ⟩`.
The Wulff set is the half-plane intersection `W = {p : ⟨p, nᵢ⟩ ≤ γᵢ for every facet i}`
(`wulffPolyHalfPlanes`).

**Results.**
* `wulff_halfplanes_eq_convexHull`: `W` is the convex hull of the vertices of the polygon.
* `wulff_support_fn_isGreatest`, `wulff_support_fn_eq_sSup`: the vertex-list support function
  `wulffSupportFn` of `Surface.WulffGeneralWalk` is the greatest value of `⟨p, n(ψ)⟩` on `W`, so it
  equals the set supremum `h_W(n) = sup_{p ∈ W} ⟨p, n⟩` (`wulffSetSupport`) at every direction.
* `wulff_halfplane_walk_energy_sq`, `wulff_halfplane_walk_minimizes`: the Wulff inequality and
  equal-area minimality for closed polygonal walks with arbitrary edge directions, with the
  crystalline energy written in the standard form `∑ ℓₖ h_W(n(ψₖ))`, `h_W` the set supremum over `W`
  (restatements of `wulff_general_walk_energy_sq` and `wulff_general_walk_minimizes`).
* `wulff_tension_convexHull`: for prescribed tensions `γᵢ > 0` on admissible normals, the Wulff
  set `{p : ⟨p, nᵢ⟩ ≤ γᵢ}` is the convex hull of the vertices of the polygon of
  `wulff_tension_shape`, and the vertex-list support function of that polygon is the support
  function of the Wulff set.

**Assumptions.** Admissible facet angles; `W` closed with `yᵢ ≥ 0`; for the energy results as in
`Surface.WulffGeneralWalk`.

**Not covered.** Curved convex bodies and continuous surface tensions, dimension three.

**Proof sketch.** Vertices lie in `W` since `γᵢ = h_W(φᵢ)` (`wulff_support_fn_facet`) and the
vertex-list maximum bounds every vertex; `W` is convex, so the hull is inside `W`. Conversely, for
`p ∈ W` and any `ψ`, the facet reduction of the one-edge walk `[(ψ, 1)]` writes `d(ψ)` as a
nonnegative combination `∑ ℓₖ d(φ_{i_k})` of facet directions with `h_W(ψ) = ∑ ℓₖ γ_{i_k}`; hence
`⟨p, n(ψ)⟩ ≤ h_W(ψ)`. If `p` were outside the (closed, convex) hull, a separating linear functional
`f`, written as `f(q) = r ⟨q, n(ψ)⟩` with `r > 0`, would give `f(p) > f(v)` for the vertex `v`
attaining `h_W(ψ)`, contradicting the bound.

Catalogue: SF-09 (unnumbered helpers).

Statement file: proofs are `sorry`; see `Coelestis/Surface/WulffConvexHull.lean`.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

/-- The half-plane intersection `{p : ⟨p, nᵢ⟩ ≤ γᵢ}` with the support numbers
`γᵢ = (w + ∑_{k<i} yₖdₖ) × dᵢ` of the polygon with first vertex `w` and edge list `T`. -/
noncomputable def wulffPolyHalfPlanes (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p | ∀ (P Q : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ), T = P ++ t :: Q →
    wulffPolyCross p (wulffPolyDir t.1) ≤ wulffPolyCross (w + wulffPolyYSum P) (wulffPolyDir t.1)}

/-- Support function of a set `S` at the outward normal `n(ψ) = (sin ψ, −cos ψ)`:
`sup_{p ∈ S} ⟨p, n(ψ)⟩`, with `⟨p, n(ψ)⟩ = p × (cos ψ, sin ψ)`. -/
noncomputable def wulffSetSupport (S : Set (ℝ × ℝ)) (ψ : ℝ) : ℝ :=
  sSup ((fun p => wulffPolyCross p (wulffPolyDir ψ)) '' S)

/-- Anisotropic energy `∑ₖ ℓₖ h_S(n(ψₖ))` of a polygonal walk, `h_S` the support function of `S`. -/
noncomputable def wulffWalkSetEnergy (S : Set (ℝ × ℝ)) (L : List (ℝ × ℝ)) : ℝ :=
  (L.map fun e => e.2 * wulffSetSupport S e.1).sum

/-! ### Main theorems -/

/-- **The Wulff polygon is the half-plane intersection.** For the convex closed Wulff polygon, the
set `{p : ⟨p, nᵢ⟩ ≤ γᵢ}` cut out by its support numbers is the convex hull of its vertices. -/
theorem wulff_halfplanes_eq_convexHull (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) :
    wulffPolyHalfPlanes w T = convexHull ℝ {u | u ∈ wulffPolyVerts w T} := by
  sorry

/-- **The vertex-list support function is the support function of `W`.** `h_W(ψ)` is the greatest
value of `⟨p, n(ψ)⟩` over the half-plane intersection `W`, for every direction `ψ`. -/
theorem wulff_support_fn_isGreatest (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (ψ : ℝ) :
    IsGreatest ((fun p => wulffPolyCross p (wulffPolyDir ψ)) '' wulffPolyHalfPlanes w T)
      (wulffSupportFn w T ψ) := by
  sorry

/-- **Set-supremum form.** `wulffSupportFn w T ψ = sup_{p ∈ W} ⟨p, n(ψ)⟩`. -/
theorem wulff_support_fn_eq_sSup (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (ψ : ℝ) :
    wulffSupportFn w T ψ = wulffSetSupport (wulffPolyHalfPlanes w T) ψ := by
  sorry

/-- The energy with the set-supremum support function of `W` equals the vertex-list energy. -/
theorem wulff_walk_set_energy_eq (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (L : List (ℝ × ℝ)) :
    wulffWalkSetEnergy (wulffPolyHalfPlanes w T) L = wulffWalkCrystEnergy w T L := by
  sorry

/-- **Wulff inequality, standard energy form.** For every closed walk with nonnegative lengths and
arbitrary edge directions, `(2A(L)) (2A(W)) ≤ E(L)²` with `E(L) = ∑ ℓₖ h_W(n(ψₖ))` and
`h_W(n) = sup_{p ∈ W} ⟨p, n⟩`, `W` the half-plane intersection. -/
theorem wulff_halfplane_walk_energy_sq (v v' w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (L : List (ℝ × ℝ)) (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace v' (wulffPolyEdgesY T))
    (hL : ∀ e ∈ L, 0 ≤ e.2) (hclosed : wulffWalkSum L = 0) :
    wulffPolyShoelace v (wulffWalkEdges L) * wulffPolyShoelace v' (wulffPolyEdgesY T) ≤
      wulffWalkSetEnergy (wulffPolyHalfPlanes w T) L ^ 2 := by
  sorry

/-- **Wulff minimality, standard energy form.** Among closed walks with the area of `W`, `W` has
least energy `∑ ℓₖ h_W(n(ψₖ))`, `h_W` the set-supremum support function of `W`. -/
theorem wulff_halfplane_walk_minimizes (v v' w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (L : List (ℝ × ℝ)) (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace v' (wulffPolyEdgesY T))
    (hL : ∀ e ∈ L, 0 ≤ e.2) (hclosed : wulffWalkSum L = 0)
    (hArea : wulffPolyShoelace v (wulffWalkEdges L) = wulffPolyShoelace v' (wulffPolyEdgesY T))
    (hγ : ∀ g ∈ wulffPolySupport w T, 0 ≤ g) :
    wulffPolyEnergy w (wulffPolyDiagY T) ≤ wulffWalkSetEnergy (wulffPolyHalfPlanes w T) L := by
  sorry

/-- **Prescribed tensions: the Wulff set is the polygon.** For admissible normals and tensions
`γᵢ > 0`, the polygon of `wulff_tension_shape` can be chosen so that the Wulff set
`{p : ⟨p, nᵢ⟩ ≤ γᵢ}` is the convex hull of its vertices and, in every direction `ψ`, the vertex-list
support function of the polygon is the greatest value of `⟨p, n(ψ)⟩` on the Wulff set. -/
theorem wulff_tension_convexHull (G : List (ℝ × ℝ)) (hA : WulffPolyAngles (G.map Prod.fst))
    (hγ : ∀ g ∈ G, 0 < g.2) :
    ∃ (w : ℝ × ℝ) (K : List (ℝ × ℝ × ℝ)),
      K.map (fun k => (k.1, k.2.1)) = G ∧ (∀ k ∈ K, 0 ≤ k.2.2) ∧ wulffPolyYSum K = 0 ∧
      0 < wulffPolyShoelace w (wulffPolyEdgesY K) ∧
      wulffTensionSet G = convexHull ℝ {u | u ∈ wulffPolyVerts w K} ∧
      ∀ ψ : ℝ, IsGreatest ((fun p => wulffPolyCross p (wulffPolyDir ψ)) '' wulffTensionSet G)
        (wulffSupportFn w K ψ) := by
  sorry

end Coelestis.Surface
