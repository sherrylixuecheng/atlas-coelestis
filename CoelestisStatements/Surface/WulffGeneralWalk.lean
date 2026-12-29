import CoelestisStatements.Surface.WulffWalkRearrangement

/-!
# SF-09 · Wulff inequality for closed polygonal walks with arbitrary edge directions

**Theory.** Planar crystalline Wulff construction, as in `Surface.WulffPolygonMinkowski` and
`Surface.WulffWalkRearrangement`: admissible facet directions `dᵢ = (cos φᵢ, sin φᵢ)` (angles
increasing, consecutive gaps including the wrap-around gap in `(0, π)`), and a **convex** Wulff
polygon `W` with first vertex `w` and edge lengths `yᵢ ≥ 0` (closed, positive area). The competitor
is any closed polygonal walk `L = [(ψₖ, ℓₖ)]`, `ℓₖ ≥ 0`, with **arbitrary** edge directions. An edge
in direction `ψ` has outward normal `n(ψ) = (sin ψ, −cos ψ)` and anisotropic energy `ℓ · h_W(n(ψ))`,
where `h_W(n) = max_{p ∈ W} ⟨p, n⟩` is the support function of `W`. Since `⟨p, n(ψ)⟩ = p × (cos ψ,
sin ψ)` and a linear function on a polygon is maximal at a vertex, `h_W` is computed as the maximum
over the vertices of `W` (`wulffSupportFn`). This is the convex (crystalline) extension of the facet
tensions: at a facet direction it is the support number `γᵢ` (`wulff_support_fn_facet`).

**Results.**
* `wulff_support_fn_facet`: `h_W` at facet direction `φᵢ` equals `γᵢ = wᵢ × dᵢ`.
* `wulff_walk_cryst_energy_facet`: for walks with edges in the facet directions, the energy
  `∑ ℓₖ h_W(ψₖ)` equals the facet energy `∑ γᵢ (total length in dᵢ)` of `Surface.WulffWalkRearrangement`.
* `wulff_walk_facet_reduction`: every walk can be replaced by a walk with edges only in the facet
  directions, with the same edge sum, the same energy and no smaller shoelace sum: an edge
  `ℓ (cos ψ, sin ψ)` with `ψ` in the cone of two consecutive facet directions `dₐ, d_b` becomes the
  two-edge path `αℓ dₐ, βℓ d_b` (`α, β ≥ 0`).
* `wulff_general_walk_energy_sq`: the Wulff inequality `(2A(L)) (2A(W)) ≤ E(L)²` for every closed walk.
* `wulff_general_walk_minimizes`: among closed walks with the area of `W`, `W` has least energy.

**Assumptions.** Admissible facet angles; `W` closed and convex (`yᵢ ≥ 0`) with positive area; for
minimality the support numbers `γᵢ ≥ 0`. Walk lengths `ℓₖ ≥ 0`; signed shoelace area, so simple,
non-convex and self-intersecting walks are all allowed.

**Not covered.** Curved convex bodies and continuous surface tensions, dimension three. That the
convex hull of the vertices of `W` is all of the half-plane intersection `{p : ⟨p, nᵢ⟩ ≤ γᵢ}` is not
proved here (it is not needed: `h_W` is defined from the vertices).

**Proof sketch.** Every vertex `u` of the convex closed walk `W` satisfies `u × dᵢ ≤ wᵢ × dᵢ` for every
facet `i` (copied from `Surface.WulffPolygonEquality`, where it is private). Reduce `ψ` modulo `2π`
into `[φ₀, φ₀ + 2π)`; it lies between two consecutive facet angles `a ≤ θ ≤ b`, `b − a ∈ (0, π)`
(possibly the wrap-around pair), and `sin(b − a) d(θ) = sin(b − θ) dₐ + sin(θ − a) d_b`. With `v` the
common vertex of the two facets, `u × d(ψ) = α (u × dₐ) + β (u × d_b) ≤ v × d(ψ)`, so `h_W(ψ) =
v × d(ψ) = α γₐ + β γ_b`: the split edge has the same energy. Splitting `e = e₁ + e₂` adds
`e₁ × e₂ = αβℓ² sin(b − a) ≥ 0` to the shoelace sum. Then apply `wulff_walk_energy_sq`.

Catalogue: SF-09 (proposed SF-09.10–SF-09.11).

Statement file: proofs are `sorry`; see `Coelestis/Surface/WulffGeneralWalk.lean`.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

/-- Vertices `w, w + y₀d₀, …` of the polygon with first vertex `w` and edge list `T` (lengths
`yᵢ`), ending with the final vertex `w + ∑ yᵢdᵢ`. -/
noncomputable def wulffPolyVerts : ℝ × ℝ → List (ℝ × ℝ × ℝ) → List (ℝ × ℝ)
  | w, [] => [w]
  | w, t :: T => w :: wulffPolyVerts (w + t.2.2 • wulffPolyDir t.1) T

/-- Support function of the Wulff polygon at the outward normal `n(ψ) = (sin ψ, −cos ψ)`:
the maximum of `⟨p, n(ψ)⟩ = p × (cos ψ, sin ψ)` over its vertices. -/
noncomputable def wulffSupportFn (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (ψ : ℝ) : ℝ :=
  ((wulffPolyVerts w T).map fun p => wulffPolyCross p (wulffPolyDir ψ)).foldr max
    (wulffPolyCross w (wulffPolyDir ψ))

/-- Anisotropic (crystalline) energy `∑ₖ ℓₖ h_W(n(ψₖ))` of a polygonal walk with arbitrary edge
directions. -/
noncomputable def wulffWalkCrystEnergy (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ)) :
    ℝ :=
  (L.map fun e => e.2 * wulffSupportFn w T e.1).sum

/-- The support function is `v × d(ψ)` for a vertex `v` maximising `u × d(ψ)` over the vertices. -/
theorem wulff_support_fn_eq (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (ψ : ℝ) (v : ℝ × ℝ)
    (hv : v ∈ wulffPolyVerts w T)
    (hmax : ∀ u ∈ wulffPolyVerts w T,
      wulffPolyCross u (wulffPolyDir ψ) ≤ wulffPolyCross v (wulffPolyDir ψ)) :
    wulffSupportFn w T ψ = wulffPolyCross v (wulffPolyDir ψ) := by
  sorry

/-- **Support function at a facet direction.** For the convex Wulff polygon, `h_W` at the facet
direction `φᵢ` is the support number `γᵢ = wᵢ × dᵢ`, `wᵢ` the start vertex of edge `i`. -/
theorem wulff_support_fn_facet (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2) (hY : wulffPolyYSum T = 0)
    (P Q : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ) (hT : T = P ++ t :: Q) :
    wulffSupportFn w T t.1 = wulffPolyCross (w + wulffPolyYSum P) (wulffPolyDir t.1) := by
  sorry

/-- **Consistency with the facet energy.** For a walk whose edges point in facet directions, the
anisotropic energy `∑ ℓₖ h_W(n(ψₖ))` equals the facet energy `∑ γᵢ (total length in dᵢ)`. -/
theorem wulff_walk_cryst_energy_facet (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2) (hY : wulffPolyYSum T = 0) :
    ∀ L : List (ℝ × ℝ), (∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1) →
      wulffWalkCrystEnergy w T L = wulffWalkEnergy w T L := by
  sorry

/-- **Facet reduction of a walk.** Each edge `ℓ (cos ψ, sin ψ)` is replaced by the two-edge path
`αℓ dₐ, βℓ d_b` in the neighbouring facet directions. The new walk has edges only in the facet
directions, the same edge sum, no smaller shoelace sum (from any start point), and its facet
energy equals the anisotropic energy `∑ ℓₖ h_W(n(ψₖ))` of the original walk. -/
theorem wulff_walk_facet_reduction (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) :
    ∀ (L : List (ℝ × ℝ)) (v : ℝ × ℝ), (∀ e ∈ L, 0 ≤ e.2) →
      ∃ L' : List (ℝ × ℝ), (∀ e ∈ L', ∃ t ∈ T, e.1 = t.1) ∧ (∀ e ∈ L', 0 ≤ e.2) ∧
        wulffWalkSum L' = wulffWalkSum L ∧
        wulffPolyShoelace v (wulffWalkEdges L) ≤ wulffPolyShoelace v (wulffWalkEdges L') ∧
        wulffWalkEnergy w T L' = wulffWalkCrystEnergy w T L := by
  sorry

/-- **Wulff inequality for closed walks with arbitrary edge directions.**
`(2A(L)) (2A(W)) ≤ E(L)²`, with `E(L) = ∑ ℓₖ h_W(n(ψₖ))` and `h_W` the support function of the
convex Wulff polygon. -/
theorem wulff_general_walk_energy_sq (v v' w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (L : List (ℝ × ℝ)) (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace v' (wulffPolyEdgesY T))
    (hL : ∀ e ∈ L, 0 ≤ e.2) (hclosed : wulffWalkSum L = 0) :
    wulffPolyShoelace v (wulffWalkEdges L) * wulffPolyShoelace v' (wulffPolyEdgesY T) ≤
      wulffWalkCrystEnergy w T L ^ 2 := by
  sorry

/-- **Wulff minimality among closed walks with arbitrary edge directions.** A closed walk with the
area of the convex Wulff polygon `W` has anisotropic energy `∑ ℓₖ h_W(n(ψₖ))` at least the energy of
`W`, provided the support numbers of `W` are nonnegative. -/
theorem wulff_general_walk_minimizes (v v' w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (L : List (ℝ × ℝ)) (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace v' (wulffPolyEdgesY T))
    (hL : ∀ e ∈ L, 0 ≤ e.2) (hclosed : wulffWalkSum L = 0)
    (hArea : wulffPolyShoelace v (wulffWalkEdges L) = wulffPolyShoelace v' (wulffPolyEdgesY T))
    (hγ : ∀ g ∈ wulffPolySupport w T, 0 ≤ g) :
    wulffPolyEnergy w (wulffPolyDiagY T) ≤ wulffWalkCrystEnergy w T L := by
  sorry

end Coelestis.Surface
