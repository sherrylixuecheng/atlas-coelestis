import CoelestisStatements.Surface.WulffWindingNumber

/-!
# SF-09 · Chains of segments, splitting, the jump of the winding number and level chains

**Theory.** Planar crystalline Wulff construction, as in `Surface.WulffWindingNumber`. Round 23
reduced the hull area floor `2|K| ≥ S(L) − δ/2` of a closed facet walk `L` to the crystalline
inequality `2 ∫ w² ≤ Q(x)` for its winding number `w`, and that inequality to *level energies*
(`wulff_winding_sq_le_of_level_energies`): closed walks bounding the level sets `{w ≥ j}`, `{w ≤ −j}` made of pieces of `L`. This
module builds the language of chains (finite lists of oriented segments), proves that splitting
edges changes nothing, that `w` jumps by the net multiplicity across a piece of the path, that
balanced chains are unions of closed walks and satisfy the shoelace formula and the Wulff
inequality, and reduces `2 ∫ w² ≤ Q(x)` to the existence of *level chains*.

**Definitions (contract).** For a chain `Γ = [(a₁, b₁), …]` of oriented segments:
`wulffChainWinding Γ p` = the sum of the ray-crossing counts `wulffEdgeCrossing aᵢ bᵢ p` (as in
`wulffWinding`); `wulffChainShoelace Γ = ∑ aᵢ × bᵢ`; `wulffChainEnergy W Γ = ∑ h_W(bᵢ − aᵢ)` with
`h_W(u) = sup_{p ∈ W} p × u`; `WulffChainBalanced Γ`: the start points and the end points agree as
multisets. `wulffPathChain vs` is the chain of consecutive points of a path; `wulffSegSplit a b ts`
splits `a → b` at `a + tᵢ (b − a)`; `wulffChainSplit Γ tss` splits every segment of a chain.

**Results.**
* `wulff_chain_split_eq`: splitting the segments of a chain at collinear points with
  parameters `0 ≤ t₁ ≤ ⋯ ≤ tₘ ≤ 1` leaves the winding number (everywhere), the shoelace sum and the
  energy (for every `W`) unchanged.
* `wulff_chain_euler_decomposition`: a balanced chain is, up to order, the union of the
  chains of finitely many closed paths.
* `wulff_chain_winding_integral`: for a balanced chain, `w_Γ` is integrable and
  `2 ∫ w_Γ = S(Γ)`.
* `wulff_chain_energy_sq`: for the convex Wulff polygon `W ∋ 0` and a balanced chain,
  `E_W(Γ) ≥ 0` and `|S(Γ)| · 2|W| ≤ E_W(Γ)²` (negative orientation via the reflected polygon `−W`).
* `wulff_walk_winding_sq_le_of_level_chains`: for a closed facet walk, if a splitting of
  its edges contains (each piece at most once) balanced chains `Γ⁺ⱼ`, `Γ⁻ⱼ` whose winding numbers are
  a.e. `1_{w ≥ j+1}` and `−1_{w ≤ −(j+1)}`, then `2 ∫ w² ≤ Q(x)`; `wulff_walk_hull_floor_of_level_chains`
  then gives the hull floor `S − δ/2 ≤ 2|K|`.
* `wulff_winding_jump`: if `m` is an interior point of a segment `c → d` and every
  segment of the closed path through `m` is a copy of `c → d` or of `d → c`, then for small `δ > 0`
  `w(m + δ n) − w(m − δ n) = #(c → d) − #(d → c)`, `n` the left normal of `c → d` (vertical
  segments included). For a piece traversed once the jump is exactly `±1`.

**Assumptions.** Closed paths (last point equal to the first); admissible facet lists with positive
area for the Wulff polygon, which must contain the origin in `wulff_chain_energy_sq` (for a facet walk the
rearrangement `R(L)` with first vertex `0`); for `wulff_walk_winding_sq_le_of_level_chains` the hypotheses of `wulff_walk_area_le`, `Q(x) > 0` and
the level chains.

**Not covered.** The existence of the level chains for every closed facet walk: splitting the
edges at all mutual crossings and at vertices of other edges (a *well-split* refinement, whose
pieces coincide or meet only at end points), labelling each piece by the value of `w` on its right
side (`wulff_winding_jump` gives the jump), the identity `w_{Γ⁺ⱼ} = 1_{w ≥ j}` a.e. (telescoping along vertical
rays) and the balance of `Γ^±ⱼ` (jumps across vertical lines). Hence `2 ∫ w² ≤ Q(x)`, the hull area
floor and the unconditional run-free hull stability remain open, now as that single combinatorial
statement.

**Proof sketch.** Splitting: for points `cₜ = a + t (b − a)`, `cₜ × c_{t'} = (t' − t)(a × b)`,
`h_W(c_{t'} − cₜ) = (t' − t) h_W(b − a)` for `t ≤ t'`, and the crossing count of `cₜ → c_{t'}` is
the bracket difference times the common "below the line" test; all three telescope. Euler: a path
lemma by induction (follow an unused segment out of the current point; the multiset balance
`starts + [a] = ends + [b]` is preserved), then peel off one closed path at a time. Shoelace and
Wulff for chains: sum `wulff_walk_winding_integral` (round 23) and the Wulff inequality for closed walks with arbitrary
directions (round 6, polar form of each segment via `Complex.arg`) over the closed paths; for the
square, `(∑ Sᵢ) A ≤ (∑ Eᵢ)²` from `Sᵢ A ≤ Eᵢ²`, `Eᵢ ≥ 0`. Reversal: `S` changes sign and
`E_{−W}(reversed) = E_W`, where `−W` is the polygon of the facet list with angles `φᵢ + π`. Level
chains: the energy of the walk against `R(L)` is `Q(x)` (round 5/6 identities), the level chains
use each piece at most once and energies are nonnegative, so `∑ E^±ⱼ ≤ Q(x)`; with `wulff_chain_winding_integral`/`wulff_chain_energy_sq`
this gives the hypotheses of `wulff_winding_sq_le_of_level_energies`. Jump: off the copies, the crossing count of each segment
changes only through the brackets of its end points on the vertical line through `m` (round 23's
`wwn_crossing_jump`), which telescope over the closed path; the copies contribute `±1` (computed
from the line equation) or, for vertical pieces, the bracket terms.

Catalogue: SF-09.

Statement file: proofs are `sorry`; see `Coelestis/Surface/WulffLevelChains.lean`.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

open Set MeasureTheory Filter Topology Pointwise

/-- Winding number of a finite list `Γ` of oriented segments `(a, b)` (a *chain*): the signed
number of crossings of the upward vertical ray from `p`, summed over the segments exactly as in
`wulffWinding`. For the chain of a closed path it is that path's winding number. -/
noncomputable def wulffChainWinding (Γ : List ((ℝ × ℝ) × (ℝ × ℝ))) (p : ℝ × ℝ) : ℤ :=
  (Γ.map fun s => wulffEdgeCrossing s.1 s.2 p).sum

/-- Shoelace sum `∑ a × b` over the oriented segments `(a, b)` of a chain. -/
def wulffChainShoelace (Γ : List ((ℝ × ℝ) × (ℝ × ℝ))) : ℝ :=
  (Γ.map fun s => wulffPolyCross s.1 s.2).sum

/-- Anisotropic energy `∑ h_W(b − a)` of a chain, with `h_W(u) = sup_{p ∈ W} p × u`; a segment of
length `ℓ` in direction `ψ` contributes `ℓ h_W(n(ψ))`. -/
noncomputable def wulffChainEnergy (W : Set (ℝ × ℝ)) (Γ : List ((ℝ × ℝ) × (ℝ × ℝ))) : ℝ :=
  (Γ.map fun s => wulffSetSupportVec W (s.2 - s.1)).sum

/-- A chain is balanced (a cycle) when the multiset of start points equals the multiset of end
points: every point starts as many segments as it ends. -/
def WulffChainBalanced (Γ : List ((ℝ × ℝ) × (ℝ × ℝ))) : Prop :=
  (Γ.map Prod.fst).Perm (Γ.map Prod.snd)

/-- The chain of segments between consecutive points of a polygonal path. -/
def wulffPathChain (vs : List (ℝ × ℝ)) : List ((ℝ × ℝ) × (ℝ × ℝ)) := vs.zip vs.tail

/-- The segment `a → b` split at the points `a + tᵢ (b − a)` for `ts = [t₁, …, tₘ]`. -/
noncomputable def wulffSegSplit (a b : ℝ × ℝ) (ts : List ℝ) : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
  wulffPathChain (a :: ((ts.map fun t => a + t • (b - a)) ++ [b]))

/-- A chain with its segments split: the `k`-th segment at the parameters `tss[k]`; segments
without a parameter list are kept whole. -/
noncomputable def wulffChainSplit : List ((ℝ × ℝ) × (ℝ × ℝ)) → List (List ℝ) →
    List ((ℝ × ℝ) × (ℝ × ℝ))
  | [], _ => []
  | s :: Γ, [] => s :: Γ
  | s :: Γ, ts :: tss => wulffSegSplit s.1 s.2 ts ++ wulffChainSplit Γ tss

/-- **Splitting a chain at collinear points (`wulff_chain_split_eq`).** Splitting each segment `a → b` of a
chain at points `a + tᵢ (b − a)` with `0 ≤ t₁ ≤ ⋯ ≤ tₘ ≤ 1` leaves the winding number (at every
point), the shoelace sum and the anisotropic energy (for every `W`) unchanged. -/
theorem wulff_chain_split_eq (W : Set (ℝ × ℝ)) : ∀ (Γ : List ((ℝ × ℝ) × (ℝ × ℝ)))
    (tss : List (List ℝ)), (∀ ts ∈ tss, (0 :: (ts ++ [1])).Pairwise (· ≤ ·)) →
    (∀ p, wulffChainWinding (wulffChainSplit Γ tss) p = wulffChainWinding Γ p) ∧
      wulffChainShoelace (wulffChainSplit Γ tss) = wulffChainShoelace Γ ∧
      wulffChainEnergy W (wulffChainSplit Γ tss) = wulffChainEnergy W Γ := by
  sorry

/-- **Euler decomposition (`wulff_chain_euler_decomposition`).** A balanced chain is, up to the order of its segments, the
union of the chains of finitely many closed paths `C.1 :: C.2` (last point equal to the first). -/
theorem wulff_chain_euler_decomposition (Γ : List ((ℝ × ℝ) × (ℝ × ℝ)))
    (hΓ : WulffChainBalanced Γ) :
    ∃ Cs : List ((ℝ × ℝ) × List (ℝ × ℝ)), (∀ C ∈ Cs, C.2.getLastD C.1 = C.1) ∧
      Γ.Perm (Cs.flatMap fun C => wulffPathChain (C.1 :: C.2)) := by
  sorry

/-- **Shoelace formula for balanced chains (`wulff_chain_winding_integral`).** For a balanced chain the winding number
is integrable and `2 ∫ w = ∑ a × b`. -/
theorem wulff_chain_winding_integral (Γ : List ((ℝ × ℝ) × (ℝ × ℝ)))
    (hΓ : WulffChainBalanced Γ) :
    Integrable (fun p => (wulffChainWinding Γ p : ℝ)) ∧
      2 * ∫ p, (wulffChainWinding Γ p : ℝ) = wulffChainShoelace Γ := by
  sorry

/-- **Wulff inequality for balanced chains (`wulff_chain_energy_sq`).** For the convex Wulff polygon `W` (an
admissible facet list with positive area) containing the origin and a balanced chain `Γ`, the
energy `E_W(Γ) = ∑ h_W(b − a)` is nonnegative and `|S(Γ)| · (2|W|) ≤ E_W(Γ)²`, where
`S(Γ) = ∑ a × b`. (For `S(Γ) < 0` the chain is compared with the reflected polygon `−W`.) -/
theorem wulff_chain_energy_sq (v' w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2) (hY : wulffPolyYSum T = 0)
    (hW : 0 < wulffPolyShoelace v' (wulffPolyEdgesY T))
    (h0 : (0 : ℝ × ℝ) ∈ wulffPolyHalfPlanes w T) (Γ : List ((ℝ × ℝ) × (ℝ × ℝ)))
    (hΓ : WulffChainBalanced Γ) :
    0 ≤ wulffChainEnergy (wulffPolyHalfPlanes w T) Γ ∧
      |wulffChainShoelace Γ| * wulffPolyShoelace v' (wulffPolyEdgesY T) ≤
        wulffChainEnergy (wulffPolyHalfPlanes w T) Γ ^ 2 := by
  sorry

/-- **The winding inequality from level chains (`wulff_walk_winding_sq_le_of_level_chains`; partial: the level chains are
hypotheses).** Let `L` be a closed facet walk with lengths `x` (hypotheses of `wulff_walk_area_le`), `Q(x) > 0`,
and `w` the winding number of its vertex path. Split the edges of `L` at collinear points
(parameters `tss`, as in `wulff_chain_split_eq`). Suppose that among the pieces there are balanced chains
`Γ⁺ⱼ`, `Γ⁻ⱼ` (`j < N`, `N` the number of edges), each piece used at most once, whose winding numbers
are, almost everywhere, the indicator of `{w ≥ j + 1}` and minus the indicator of
`{w ≤ −(j + 1)}`. Then `2 ∫ w² ≤ Q(x)`. -/
theorem wulff_walk_winding_sq_le_of_level_chains (v : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (L : List (ℝ × ℝ)) (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0)
    (hQ : 0 < wulffPolyMixed (wulffPolyDiagX T)) (tss : List (List ℝ))
    (htss : ∀ ts ∈ tss, (0 :: (ts ++ [1])).Pairwise (· ≤ ·))
    (ΓP ΓN : ℕ → List ((ℝ × ℝ) × (ℝ × ℝ)))
    (hbal : ∀ j < L.length, WulffChainBalanced (ΓP j) ∧ WulffChainBalanced (ΓN j))
    (hlev : ∀ j < L.length,
      (∀ᵐ p, wulffChainWinding (ΓP j) p =
        if (j : ℤ) + 1 ≤ wulffWinding (wulffWalkVerts v L) p then 1 else 0) ∧
      (∀ᵐ p, wulffChainWinding (ΓN j) p =
        if wulffWinding (wulffWalkVerts v L) p ≤ -((j : ℤ) + 1) then -1 else 0))
    (hsub : ((List.range L.length).flatMap fun j => ΓP j ++ ΓN j).Subperm
      (wulffChainSplit (wulffPathChain (wulffWalkVerts v L)) tss)) :
    2 * (∫ p, (wulffWinding (wulffWalkVerts v L) p : ℝ) ^ 2) ≤
      wulffPolyMixed (wulffPolyDiagX T) := by
  sorry

/-- **Hull area floor from level chains.** Under the hypotheses of `wulff_walk_winding_sq_le_of_level_chains` the hull area floor
`S(L) − δ/2 ≤ 2|K|` holds, `δ = Q(x) − S(L)`, `K` the vertex hull (`wulff_walk_hull_floor_of_winding` with `wulff_walk_winding_sq_le_of_level_chains`). -/
theorem wulff_walk_hull_floor_of_level_chains (v : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (L : List (ℝ × ℝ)) (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0)
    (hQ : 0 < wulffPolyMixed (wulffPolyDiagX T)) (tss : List (List ℝ))
    (htss : ∀ ts ∈ tss, (0 :: (ts ++ [1])).Pairwise (· ≤ ·))
    (ΓP ΓN : ℕ → List ((ℝ × ℝ) × (ℝ × ℝ)))
    (hbal : ∀ j < L.length, WulffChainBalanced (ΓP j) ∧ WulffChainBalanced (ΓN j))
    (hlev : ∀ j < L.length,
      (∀ᵐ p, wulffChainWinding (ΓP j) p =
        if (j : ℤ) + 1 ≤ wulffWinding (wulffWalkVerts v L) p then 1 else 0) ∧
      (∀ᵐ p, wulffChainWinding (ΓN j) p =
        if wulffWinding (wulffWalkVerts v L) p ≤ -((j : ℤ) + 1) then -1 else 0))
    (hsub : ((List.range L.length).flatMap fun j => ΓP j ++ ΓN j).Subperm
      (wulffChainSplit (wulffPathChain (wulffWalkVerts v L)) tss)) :
    wulffPolyShoelace v (wulffWalkEdges L) -
        (wulffPolyMixed (wulffPolyDiagX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2 ≤
      2 * (volume (convexHull ℝ {u | u ∈ wulffWalkVerts v L})).toReal := by
  sorry

/-- **The jump of the winding number across a piece of the path (`wulff_winding_jump`).** Let `c → d`
(`c ≠ d`) be a segment and `m` an interior point of it such that every segment of the closed path
through `m` is a copy of `c → d` in one of the two orientations. Then, crossing the segment at `m`
from its right side to its left side (along the left normal `n = (c.2 − d.2, d.1 − c.1)`), the
winding number jumps by the number of copies of `c → d` minus the number of copies of `d → c`:
`w(m + δ n) − w(m − δ n) = #(c → d) − #(d → c)` for all small `δ > 0`. In particular it jumps by
exactly `±1` across a piece traversed once. Vertical pieces included. -/
theorem wulff_winding_jump (a : ℝ × ℝ) (vs : List (ℝ × ℝ)) (hcl : vs.getLastD a = a)
    (c d m : ℝ × ℝ) (hcd : c ≠ d) (hm : m ∈ openSegment ℝ c d)
    (hon : ∀ e ∈ wulffPathChain (a :: vs), m ∈ segment ℝ e.1 e.2 → e = (c, d) ∨ e = (d, c)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      wulffWinding (a :: vs) (m + δ • (c.2 - d.2, d.1 - c.1)) -
          wulffWinding (a :: vs) (m - δ • (c.2 - d.2, d.1 - c.1)) =
        ((wulffPathChain (a :: vs)).count (c, d) : ℤ) -
          ((wulffPathChain (a :: vs)).count (d, c) : ℤ) := by
  sorry

end Coelestis.Surface
