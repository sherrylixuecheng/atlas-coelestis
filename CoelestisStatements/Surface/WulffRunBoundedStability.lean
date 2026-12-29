import CoelestisStatements.Surface.WulffRearrangementStability

/-!
# SF-09 · Stability of the rearrangement equality for walks with a bounded number of edges

**Theory.** Planar crystalline Wulff construction, as in `Surface.WulffRearrangementStability`: an
admissible facet angle list `Φ`, a closed walk `L` with nonnegative lengths and edges in the facet
directions, per-direction lengths `xᵢ` (entries `T = [(φᵢ, xᵢ, ·)]`), `S(L)` its shoelace sum and
`Q(x)` that of its convex rearrangement `R(L)` (the convex polygon with lengths `xᵢ`), so
`Q(x) − S(L) ≥ 0` (`wulff_walk_area_le`). At `Q(x) = S(L) > 0` the vertex hull of `L` is a translate of `R(L)`
(`wulff_walk_eq_hull_translate`). This module proves the stable version for walks with a bounded number of edges.

**Result.** `wulff_walk_runbounded_hull_stable`: fix `Φ`, an edge bound `R`, a length bound `M`, an
area floor `σ > 0` and `ε > 0`. There is `δ > 0` such that every such walk with at most `R` edges,
total length `≤ M`, `S(L) ≥ σ` and `Q(x) − S(L) ≤ δ` has, for some translation `c`, its vertex hull
and `c + R(L)` within Hausdorff distance `ε` (sup norm, two-sided point form). Hence every vertex of
`L` is within `ε` of `c + R(L)`.
`wulff_walk_runbounded_vertex_near_boundary`: under the same hypotheses every vertex `u` of `L` is
within `ε` of `c + R(L)` and `c + R(L)` lies in a half-plane `{q × d(ψ) ≤ u × d(ψ) + ε}`, so `u` is
within `ε` of a supporting line of `c + R(L)` as well (vertices near `∂(c + R(L))`). Its second half
rests on a direct estimate without compactness (helper `wrb_vertex_slack`): for `η > 0` every vertex
lies within `δ/(2η) + 4Nη` of a supporting line of the vertex set, using the nearest edge of length
`≥ η` before or after it and `wulff_walk_near_support_line`.

**Assumptions.** All explicit: the hypotheses of `wulff_walk_area_le`, `L.length ≤ R` (merging consecutive edges
of equal direction changes neither the edge sum, the shoelace sum, the per-direction lengths nor the
vertex hull, so this is the bound on the number of runs for run-merged walks), `∑ ℓₖ ≤ M`, and
`σ ≤ S(L)` with `σ > 0`.

**Not covered.** The degenerate limit `S → 0`: there the hull form fails (the closed walk
`+1, −1, +1, −1` along one line has `S = Q = 0`, hull a unit segment, `R(L)` a segment of length
`2`), and only a boundary form (vertices near `∂(c + R(L))`) can hold; the run-free version (fails
for compactness reasons, spike counterexample of round 18).

**Proof sketch.** Fix a direction word `Ψ` (finitely many for `≤ R` edges over the finite list `Φ`).
Walks with this word are parametrized by `ℓ ∈ [0, M]^n`; the set `K` of closed ones with `S ≥ σ` is
compact, and `S`, `Q`, the per-direction lengths are continuous. At a point of `K` with `Q = S`,
`wulff_walk_eq_hull_translate` gives `hull(L*) = c + R(L*)`; `wulff_poly_hull_lipschitz` (Lipschitz dependence of polygon hulls on lengths,
applied to the walk and to the rearrangement) makes the goodness set a neighbourhood of that point.
On the compact rest of `K` the deficit `Q − S` is positive, hence has a positive minimum. Translate
to general first vertices and take the minimum over the finitely many words.

Catalogue: SF-09 (numbering proposed after `wulff_walk_rearrangement_near_wulff`).

Statement file: proofs are `sorry`; see `Coelestis/Surface/WulffRunBoundedStability.lean`.
-/

set_option autoImplicit false

open Real
open scoped Pointwise

namespace Coelestis.Surface

open Set

/-- **Run-bounded stability of the rearrangement equality (hull form).** Fix an admissible facet
angle list `Φ`, an edge bound `R`, a length bound `M`, an area floor `σ > 0` and `ε > 0`. There is
`δ > 0` such that every closed walk `L` with nonnegative lengths, edges in the facet directions,
per-direction lengths `xᵢ` recorded in `T` (`T.map Prod.fst = Φ`), at most `R` edges, total length
`≤ M`, shoelace sum `S(L) ≥ σ` and `Q(x) − S(L) ≤ δ` has, for some `c`, its vertex hull and
`c + R(L)` (`R(L)` the vertex hull of the convex polygon with lengths `xᵢ` started at `v'`) within
`ε` of each other in both directions (sup norm). -/
theorem wulff_walk_runbounded_hull_stable (Φ : List ℝ) (hA : WulffPolyAngles Φ) (R : ℕ)
    (M σ ε : ℝ) (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (v v' : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ)),
      T.map Prod.fst = Φ → (∀ e ∈ L, 0 ≤ e.2) →
      (∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1) →
      (∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) → wulffWalkSum L = 0 →
      L.length ≤ R → (L.map Prod.snd).sum ≤ M →
      σ ≤ wulffPolyShoelace v (wulffWalkEdges L) →
      wulffPolyShoelace v' (wulffPolyEdgesX T) - wulffPolyShoelace v (wulffWalkEdges L) ≤ δ →
      ∃ c : ℝ × ℝ,
        (∀ p ∈ convexHull ℝ {u | u ∈ wulffWalkVerts v L},
          ∃ q ∈ c +ᵥ convexHull ℝ {u | u ∈ wulffPolyVerts v' (wulffPolyDiagX T)}, ‖p - q‖ ≤ ε) ∧
        (∀ q ∈ c +ᵥ convexHull ℝ {u | u ∈ wulffPolyVerts v' (wulffPolyDiagX T)},
          ∃ p ∈ convexHull ℝ {u | u ∈ wulffWalkVerts v L}, ‖p - q‖ ≤ ε) := by
  sorry

/-- **Run-bounded stability, vertex form.** Under the hypotheses of
`wulff_walk_runbounded_hull_stable`, every vertex `u` of `L` is within `ε` of `c + R(L)`, and
`c + R(L)` lies in the half-plane `{q | q × d(ψ) ≤ u × d(ψ) + ε}` for some direction `ψ`: `u` is
within `ε` of `c + R(L)` and within `ε` of one of its supporting lines. -/
theorem wulff_walk_runbounded_vertex_near_boundary (Φ : List ℝ) (hA : WulffPolyAngles Φ) (R : ℕ)
    (M σ ε : ℝ) (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (v v' : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ)),
      T.map Prod.fst = Φ → (∀ e ∈ L, 0 ≤ e.2) →
      (∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1) →
      (∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) → wulffWalkSum L = 0 →
      L.length ≤ R → (L.map Prod.snd).sum ≤ M →
      σ ≤ wulffPolyShoelace v (wulffWalkEdges L) →
      wulffPolyShoelace v' (wulffPolyEdgesX T) - wulffPolyShoelace v (wulffWalkEdges L) ≤ δ →
      ∃ c : ℝ × ℝ, ∀ u ∈ wulffWalkVerts v L,
        (∃ q ∈ c +ᵥ convexHull ℝ {u | u ∈ wulffPolyVerts v' (wulffPolyDiagX T)}, ‖u - q‖ ≤ ε) ∧
        ∃ ψ : ℝ, ∀ q ∈ c +ᵥ convexHull ℝ {u | u ∈ wulffPolyVerts v' (wulffPolyDiagX T)},
          wulffPolyCross q (wulffPolyDir ψ) ≤ wulffPolyCross u (wulffPolyDir ψ) + ε := by
  sorry


/-! Proof-only definitions of the proof file, mirrored verbatim (landing 2026-12-28) so that both
trees declare the same definitions. No theorem statement uses them. -/

section ProofOnlyMirror

open Real
open scoped Pointwise
open Set Filter Topology

/-- Walk with direction word `Ψ` and lengths `ℓ` (proof-only). -/
noncomputable def wrbWalk {n : ℕ} (Ψ ℓ : Fin n → ℝ) : List (ℝ × ℝ) :=
  List.ofFn fun k => (Ψ k, ℓ k)

/-- Facet entries `(φ, x_φ, 0)` of the walk `wrbWalk Ψ ℓ` on the angle list `Φ` (proof-only). -/
noncomputable def wrbFacets (Φ : List ℝ) {n : ℕ} (Ψ ℓ : Fin n → ℝ) : List (ℝ × ℝ × ℝ) :=
  Φ.map fun φ => (φ, wulffWalkLength (wrbWalk Ψ ℓ) φ, 0)

/-- Two-sided `ε`-closeness of two sets (proof-only). -/
def wrbNear (ε : ℝ) (A B : Set (ℝ × ℝ)) : Prop :=
  (∀ p ∈ A, ∃ q ∈ B, ‖p - q‖ ≤ ε) ∧ ∀ q ∈ B, ∃ p ∈ A, ‖p - q‖ ≤ ε

end ProofOnlyMirror

end Coelestis.Surface
