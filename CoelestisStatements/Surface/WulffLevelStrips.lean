import CoelestisStatements.Surface.WulffLevelChains

/-!
# SF-09 · Existence of level chains: strip refinement, level labels, winding identity, balance

**Theory.** Planar crystalline Wulff construction, as in `Surface.WulffLevelChains`. Round 24 reduced
the crystalline inequality `2 ∫ w² ≤ Q(x)` for the winding number `w` of a closed facet walk, and
with it the hull area floor `2|K| ≥ S(L) − δ/2` (`δ = Q(x) − S(L)`), to the existence of *level
chains* (`wulff_walk_winding_sq_le_of_level_chains`): balanced chains made of pieces of the walk, each piece used at most once, whose
winding numbers are a.e. `1_{w ≥ j}` and `−1_{w ≤ −j}`. This module constructs them for every
closed facet walk, with no genericity assumption, and so proves `2 ∫ w² ≤ Q(x)`, the hull floor
and the run-free hull stability unconditionally.

**Construction.** (1) *Strip refinement* (`wulff_strip_refinement_exists`): split every non-vertical edge at the
abscissae `X` of all vertices and of all crossings of the lines of two edges, and every vertical
edge at the heights `Y` of all vertices and of all edges at abscissae in `X`. The pieces then live
in vertical strips: non-vertical pieces whose abscissa ranges overlap have the same range, and
either coincide up to orientation or keep their vertical order over the whole closed range;
vertical pieces on one line coincide or have disjoint interiors, and no end point lies inside a
vertical piece (`WulffStripRefined`). (2) *Labels*: a piece `s` with positive net multiplicity `n`
(copies minus reversed copies) separates `A = w(mid s)` from `B = A + dir(s) · n`, the value on the
other side; it is put once into the level chain `ℓ` for every `min A B < ℓ ≤ max A B`
(`wulffLevelChain`). (3) *Winding identity* (`wulff_level_chain_winding`): on every vertical line the labelled steps
telescope, `w_{Γ_ℓ} = [ℓ ≤ w] − [ℓ ≤ 0]` at every point. (4) *Balance* (`wulff_level_chain_balanced`): a chain is
balanced if, on every vertical line and for all but finitely many heights `y`, the start points
above `y` equal the end points above `y`; for a level chain this count is the jump of
`[ℓ ≤ w]` across the line minus the labelled vertical pieces, which cancel. (5) Each piece is used
at most `n` times over the levels `−(N − 1), …, N` (`wulff_level_chains_subperm`).

**Definitions (contract).** `wulffSegSign`, `wulffSegMid`, `wulffSegDir`, `wulffSegNet`,
`wulffLevelChain`, `WulffStripRefined`.

**Results.**
* `wulff_level_chain_winding`: for a strip-refined chain `P`, at every point
  `w_{Γ_ℓ} = [ℓ ≤ w_P] − [ℓ ≤ 0]`.
* `wulff_level_chain_balanced`: for a balanced strip-refined chain every level chain is
  balanced.
* `wulff_level_chains_subperm`: the level chains `1, …, N` and `0, −1, …, −(N − 1)`
  together form a sub-multiset of `P`.
* `wulff_strip_refinement_exists`: every chain has a strip refinement by admissible
  split parameters.
* `wulff_walk_winding_sq_le`: for a closed facet walk (hypotheses of `wulff_walk_area_le`) with
  `Q(x) > 0`, `2 ∫ w² ≤ Q(x)`.
* `wulff_walk_hull_floor`: the hull area floor `S − δ/2 ≤ 2|K|`.
* `wulff_walk_hull_stable`: run-free hull stability with a uniform constant, without the
  winding hypothesis of round 23's `wulff_walk_hull_stable_of_winding_ineq`.

**Assumptions.** As in `wulff_walk_winding_sq_le_of_level_chains` and round 23 (admissible angles, nonnegative lengths, facet
directions, lengths `x`, closed walk, `Q(x) > 0`; for `wulff_walk_hull_stable` `S(L) > 0`, `Q(x) < 3 S(L)`, the box
bound and the floor `σ`). No general-position assumption: overlapping and repeated edges,
vertical edges and several pieces through one point are allowed.

**Not covered.** Curves (round 17's steps 3–4), the named-`T'` form of `wulff_walk_deficit_stability`/`wulff_walk_rearrangement_near_wulff`, the
degenerate limit `S → 0`, non-polygonal `W`, dimension three.

**Proof sketch.** Threshold identity (`wls_threshold`): for steps `σᵢ [y < kᵢ]` ordered like
reference heights `gᵢ`, if each group of equal `g` contributes the change of `[ℓ ≤ ·]` across it,
the labelled steps sum to `[ℓ ≤ W(y)] − [ℓ ≤ 0]`; induction on the number of distinct heights
above `y`. In a strip the reference heights are the midpoint heights and the coincident pieces
are copies of one segment, which gives the group condition. Balance: the start-minus-end count of
any chain above `y` on the line `x = t₀` equals (crossing count just left) − (crossing count on the
line) − (vertical pieces covering `(t₀, y)`); for `P` it vanishes by balance, for `Γ_ℓ` it is
`[ℓ ≤ L] − [ℓ ≤ R] − ([ℓ ≤ L] − [ℓ ≤ R])` with `L, R` the values of `w_P` left of and on the line.
Refinement: consecutive split parameters leave no point of `X` (or `Y`) inside a piece; two
non-vertical pieces over one range lie on lines that do not cross inside it.

Catalogue: SF-09.

Statement file: proofs are `sorry`; see `Coelestis/Surface/WulffLevelStrips.lean`.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

open Set MeasureTheory Filter Topology Pointwise

/-! ### Definitions -/

/-- The bracket sign of a segment `s = (a, b)` at abscissa `t`: `[b.1 ≤ t] − [a.1 ≤ t]`, so that the
ray-crossing count of `s` at `p` is this sign times `[p.2 < height of s at p.1]`. It is `+1` on the
half-open abscissa range of a leftward segment, `−1` on that of a rightward one, `0` otherwise. -/
noncomputable def wulffSegSign (s : (ℝ × ℝ) × (ℝ × ℝ)) (t : ℝ) : ℤ :=
  (if s.2.1 ≤ t then 1 else 0) - (if s.1.1 ≤ t then 1 else 0)

/-- Midpoint of a segment. -/
noncomputable def wulffSegMid (s : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ :=
  ((s.1.1 + s.2.1) / 2, (s.1.2 + s.2.2) / 2)

/-- Orientation sign of a segment: for a non-vertical segment `+1` if it runs leftwards and `−1`
if it runs rightwards (the jump of the winding number from just above to just below it); for a
vertical segment `+1` if it runs upwards, `−1` downwards, `0` if it is a point (the jump from just
right to just left of it). -/
noncomputable def wulffSegDir (s : (ℝ × ℝ) × (ℝ × ℝ)) : ℤ :=
  if s.1.1 = s.2.1 then
    (if s.1.2 < s.2.2 then 1 else 0) - (if s.2.2 < s.1.2 then 1 else 0)
  else if s.2.1 < s.1.1 then 1 else -1

/-- Net multiplicity of the oriented segment `s` in the chain `P`: copies of `s` minus copies of the
reversed segment. -/
noncomputable def wulffSegNet (P : List ((ℝ × ℝ) × (ℝ × ℝ))) (s : (ℝ × ℝ) × (ℝ × ℝ)) : ℤ :=
  (P.count s : ℤ) - (P.count s.swap : ℤ)

/-- **Level chain** of `P` at level `ℓ ∈ ℤ`. A piece `s` of `P` with positive net multiplicity `n`
separates the value `A = w_P(mid s)` (just above `s`, or just right of a vertical `s`) from
`B = A + dir(s) · n` (just below, or just left); it is put, once, into the level chains of the
levels `ℓ` with `min A B < ℓ ≤ max A B`. Opposite copies cancel and are not used. -/
noncomputable def wulffLevelChain (P : List ((ℝ × ℝ) × (ℝ × ℝ))) (ℓ : ℤ) :
    List ((ℝ × ℝ) × (ℝ × ℝ)) :=
  P.dedup.filter fun s =>
    0 < wulffSegNet P s ∧
      min (wulffChainWinding P (wulffSegMid s))
          (wulffChainWinding P (wulffSegMid s) + wulffSegDir s * wulffSegNet P s) < ℓ ∧
      ℓ ≤ max (wulffChainWinding P (wulffSegMid s))
          (wulffChainWinding P (wulffSegMid s) + wulffSegDir s * wulffSegNet P s)

/-- **Strip-refined chain.** There is a finite set `X` of abscissae containing the abscissae of all
end points, none of them strictly inside the abscissa range of a piece (so non-vertical pieces
whose ranges overlap have the same range: they live in one vertical strip). Two non-vertical
pieces over the same range coincide (up to orientation) if their midpoints have the same height,
and otherwise keep their vertical order over the whole closed range. Two vertical pieces on one
line whose open height ranges meet coincide up to orientation, and no end point of a piece on that
line lies strictly inside a vertical piece. -/
def WulffStripRefined (P : List ((ℝ × ℝ) × (ℝ × ℝ))) : Prop :=
  ∃ X : List ℝ,
    (∀ s ∈ P, s.1.1 ∈ X ∧ s.2.1 ∈ X) ∧
    (∀ s ∈ P, ∀ x ∈ X, ¬ (min s.1.1 s.2.1 < x ∧ x < max s.1.1 s.2.1)) ∧
    (∀ s ∈ P, ∀ s' ∈ P, s.1.1 ≠ s.2.1 → min s.1.1 s.2.1 = min s'.1.1 s'.2.1 →
      max s.1.1 s.2.1 = max s'.1.1 s'.2.1 →
      ((wulffSegMid s).2 = (wulffSegMid s').2 → s' = s ∨ s' = s.swap) ∧
      ((wulffSegMid s).2 ≤ (wulffSegMid s').2 → ∀ t, min s.1.1 s.2.1 ≤ t →
        t ≤ max s.1.1 s.2.1 → wulffEdgeHeight s.1 s.2 t ≤ wulffEdgeHeight s'.1 s'.2 t)) ∧
    (∀ s ∈ P, ∀ s' ∈ P, s.1.1 = s.2.1 → s'.1.1 = s'.2.1 → s.1.1 = s'.1.1 → ∀ y : ℝ,
      min s.1.2 s.2.2 < y → y < max s.1.2 s.2.2 → min s'.1.2 s'.2.2 < y →
      y < max s'.1.2 s'.2.2 → s' = s ∨ s' = s.swap) ∧
    (∀ s ∈ P, ∀ s' ∈ P, s.1.1 = s.2.1 → ∀ e ∈ [s'.1, s'.2], e.1 = s.1.1 →
      ¬ (min s.1.2 s.2.2 < e.2 ∧ e.2 < max s.1.2 s.2.2))

/-- **Level winding identity (`wulff_level_chain_winding`).** For a strip-refined chain `P`, the winding number of
the level chain `ℓ` is `[ℓ ≤ w_P] − [ℓ ≤ 0]` at every point. -/
theorem wulff_level_chain_winding (P : List ((ℝ × ℝ) × (ℝ × ℝ))) (hP : WulffStripRefined P)
    (ℓ : ℤ) (p : ℝ × ℝ) :
    wulffChainWinding (wulffLevelChain P ℓ) p =
      (if ℓ ≤ wulffChainWinding P p then 1 else 0) - (if ℓ ≤ 0 then 1 else 0) := by
  sorry

/-- **Balance of the level chains (`wulff_level_chain_balanced`).** For a balanced strip-refined chain, every level
chain is balanced. -/
theorem wulff_level_chain_balanced (P : List ((ℝ × ℝ) × (ℝ × ℝ))) (hP : WulffStripRefined P)
    (hbal : WulffChainBalanced P) (ℓ : ℤ) : WulffChainBalanced (wulffLevelChain P ℓ) := by
  sorry

/-- **The level chains use each piece of `P` at most once (`wulff_level_chains_subperm`).** The levels `1, …, N` and
`0, −1, …, −(N − 1)` together form a sub-multiset of `P`. -/
theorem wulff_level_chains_subperm (P : List ((ℝ × ℝ) × (ℝ × ℝ))) (N : ℕ) :
    ((List.range N).flatMap fun j : ℕ =>
      wulffLevelChain P ((j : ℤ) + 1) ++ wulffLevelChain P (-(j : ℤ))).Subperm P := by
  sorry

/-- **Strip refinement (`wulff_strip_refinement_exists`).** Every chain of segments can be split at collinear points
(parameters `tss`, monotone in `[0, 1]`) into a strip-refined chain. -/
theorem wulff_strip_refinement_exists (Γ : List ((ℝ × ℝ) × (ℝ × ℝ))) :
    ∃ tss : List (List ℝ), (∀ ts ∈ tss, (0 :: (ts ++ [1])).Pairwise (· ≤ ·)) ∧
      WulffStripRefined (wulffChainSplit Γ tss) := by
  sorry

/-- **The crystalline winding inequality (`wulff_walk_winding_sq_le`).** For a closed facet walk `L` with lengths
`x` (hypotheses of `wulff_walk_area_le`) and `Q(x) > 0`, the winding number `w` of its vertex path satisfies
`2 ∫ w² ≤ Q(x)`. -/
theorem wulff_walk_winding_sq_le (v : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (L : List (ℝ × ℝ)) (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0)
    (hQ : 0 < wulffPolyMixed (wulffPolyDiagX T)) :
    2 * (∫ p, (wulffWinding (wulffWalkVerts v L) p : ℝ) ^ 2) ≤
      wulffPolyMixed (wulffPolyDiagX T) := by
  sorry

/-- **Hull area floor (`wulff_walk_hull_floor`).** For a closed facet walk as in `wulff_walk_winding_sq_le`, its vertex hull `K`
satisfies `S(L) − δ/2 ≤ 2|K|`, `δ = Q(x) − S(L)`. -/
theorem wulff_walk_hull_floor (v : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (L : List (ℝ × ℝ)) (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0)
    (hQ : 0 < wulffPolyMixed (wulffPolyDiagX T)) :
    wulffPolyShoelace v (wulffWalkEdges L) -
        (wulffPolyMixed (wulffPolyDiagX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2 ≤
      2 * (volume (convexHull ℝ {u | u ∈ wulffWalkVerts v L})).toReal := by
  sorry

/-- **Run-free hull stability (`wulff_walk_hull_stable`).** For admissible angles `φs`, a box bound `M` and a floor
`σ > 0` there is `C > 0` such that for every facet list `T` on `φs` with `|xᵢ| ≤ M` and `Q(x) ≥ σ`
and every closed facet walk with lengths `x` (hypotheses of `wulff_walk_area_le`), `S(L) > 0` and
`Q(x) < 3 S(L)`, the hull area floor `S − δ/2 ≤ 2|K|` holds and the conclusion of round 23's
`wulff_walk_hull_stable_of_winding_ineq` holds; the winding inequality is now proved (`wulff_walk_winding_sq_le`). -/
theorem wulff_walk_hull_stable (φs : List ℝ) (hA : WulffPolyAngles φs)
    (M σ : ℝ) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : List (ℝ × ℝ × ℝ), T.map Prod.fst = φs → (∀ t ∈ T, |t.2.1| ≤ M) →
      σ ≤ wulffPolyMixed (wulffPolyDiagX T) →
      ∀ (v v' : ℝ × ℝ) (L : List (ℝ × ℝ)), (∀ e ∈ L, 0 ≤ e.2) →
      (∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1) →
      (∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) → wulffWalkSum L = 0 →
      0 < wulffPolyShoelace v (wulffWalkEdges L) →
      wulffPolyMixed (wulffPolyDiagX T) < 3 * wulffPolyShoelace v (wulffWalkEdges L) →
      wulffPolyShoelace v (wulffWalkEdges L) - (wulffPolyMixed (wulffPolyDiagX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2 ≤
        2 * (MeasureTheory.volume (convexHull ℝ {u | u ∈ wulffWalkVerts v L})).toReal ∧
      ∃ (w : ℝ × ℝ) (Z : List (ℝ × ℝ × ℝ)),
        Z.map (fun t => (t.1, t.2.1)) = T.map (fun t => (t.1, t.2.1)) ∧
        (∀ t ∈ Z, 0 ≤ t.2.2) ∧
        wulffPolyShoelace w (wulffPolyEdgesY Z) * wulffPolyMixed (wulffPolyDiagX T) ≤
          (wulffPolyShoelace v (wulffWalkEdges L) + T.length *
            (wulffPolyMixed (wulffPolyDiagX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2) ^ 2 ∧
        ∀ lam η : ℝ, lam = wulffPolyMixed Z / wulffPolyMixed (wulffPolyDiagX T) →
          η = (Z.map fun t => |t.2.2 - lam * t.2.1|).sum →
          C * η ^ 2 ≤
            (wulffPolyShoelace v (wulffWalkEdges L) + T.length *
                (wulffPolyMixed (wulffPolyDiagX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2) ^ 2 -
              (wulffPolyShoelace v (wulffWalkEdges L) -
          (wulffPolyMixed (wulffPolyDiagX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2) *
                wulffPolyMixed (wulffPolyDiagX T) ∧
          (∀ k ∈ convexHull ℝ {u | u ∈ wulffWalkVerts v L},
            ∃ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts v' (wulffPolyDiagX T)},
              ‖k - ((w - lam • v') + lam • q)‖ ≤ η) ∧
          (∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts v' (wulffPolyDiagX T)},
            ∃ k ∈ convexHull ℝ {u | u ∈ wulffWalkVerts v L},
              ‖k - ((w - lam • v') + lam • q)‖ ≤ η + 4 * (Z.map fun t => t.2.2).sum *
                Real.sqrt ((wulffPolyShoelace w (wulffPolyEdgesY Z) -
                  (wulffPolyShoelace v (wulffWalkEdges L) -
          (wulffPolyMixed (wulffPolyDiagX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2)) /
                  (wulffPolyShoelace v (wulffWalkEdges L) -
          (wulffPolyMixed (wulffPolyDiagX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2))) := by
  sorry


/-! Proof-only definitions of the proof file, mirrored verbatim (landing 2026-12-28) so that both
trees declare the same definitions. No theorem statement uses them. -/

section ProofOnlyMirror

open Real
open Set MeasureTheory Filter Topology Pointwise

/-- End points of `s` on the vertical line `x = t₀` above the height `y`: start minus end. -/
noncomputable def wlsPhi (s : (ℝ × ℝ) × (ℝ × ℝ)) (t0 y : ℝ) : ℤ :=
  (if s.1.1 = t0 ∧ y < s.1.2 then 1 else 0) - (if s.2.1 = t0 ∧ y < s.2.2 then 1 else 0)

/-- The crossing count of `s` just left of the line `x = t₀` at height `y`. -/
noncomputable def wlsCrossL (s : (ℝ × ℝ) × (ℝ × ℝ)) (t0 y : ℝ) : ℤ :=
  if y < wulffEdgeHeight s.1 s.2 t0 then
    (if s.2.1 < t0 then 1 else 0) - (if s.1.1 < t0 then 1 else 0) else 0

/-- Upward (`+1`) or downward (`−1`) covering of the point `(t₀, y)` by a vertical segment. -/
noncomputable def wlsJv (s : (ℝ × ℝ) × (ℝ × ℝ)) (t0 y : ℝ) : ℤ :=
  if s.1.1 = t0 ∧ s.2.1 = t0 then (if y < s.2.2 then 1 else 0) - (if y < s.1.2 then 1 else 0)
  else 0

/-- Slope and intercept of the line through a non-vertical segment, and the abscissa where the
lines of two segments meet (an arbitrary value if they are parallel). -/
noncomputable def wlsSlope (e : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := (e.2.2 - e.1.2) / (e.2.1 - e.1.1)

noncomputable def wlsIcpt (e : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := e.1.2 - wlsSlope e * e.1.1

noncomputable def wlsCrossX (e e' : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  (wlsIcpt e' - wlsIcpt e) / (wlsSlope e - wlsSlope e')

/-- Parameters `(z − lo)/d ∈ (0, 1)` of the points of `Z`, sorted increasingly without repetition. -/
noncomputable def wlsParams (Z : List ℝ) (lo d : ℝ) : List ℝ :=
  Finset.sort (((Z.map fun z => (z - lo) / d).toFinset.filter fun u => 0 < u ∧ u < 1))

/-- Abscissae and heights used for the refinement. -/
noncomputable def wlsXs (Γ : List ((ℝ × ℝ) × (ℝ × ℝ))) : List ℝ :=
  Γ.map (fun e => e.1.1) ++ Γ.map (fun e => e.2.1) ++ Γ.flatMap fun e => Γ.map (wlsCrossX e)

noncomputable def wlsYs (Γ : List ((ℝ × ℝ) × (ℝ × ℝ))) : List ℝ :=
  Γ.map (fun e => e.1.2) ++ Γ.map (fun e => e.2.2) ++
    Γ.flatMap fun e => (wlsXs Γ).map (wulffEdgeHeight e.1 e.2)

noncomputable def wlsTs (Γ : List ((ℝ × ℝ) × (ℝ × ℝ))) (e : (ℝ × ℝ) × (ℝ × ℝ)) : List ℝ :=
  if e.1.1 = e.2.1 then wlsParams (wlsYs Γ) e.1.2 (e.2.2 - e.1.2)
  else wlsParams (wlsXs Γ) e.1.1 (e.2.1 - e.1.1)

end ProofOnlyMirror

end Coelestis.Surface
