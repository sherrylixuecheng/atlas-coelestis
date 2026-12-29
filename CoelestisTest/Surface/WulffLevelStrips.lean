import Coelestis.Surface.WulffLevelStrips
import CoelestisTest.Surface.WulffLevelChains

/-!
# Tests for SF-09 · existence of level chains and the crystalline winding inequality

Fixtures: the unit square `unitSq` (round 23) and the `2 × 2` square walk `sqWalk` with facet list
`sqT` (`S = Q = 8`, rounds 20/22/23).
Checks:
* known answers for the definitions: orientation signs of a rightward, an upward and a leftward
  segment; the net multiplicity `2 − 1 = 1` of a segment with two copies and one reversed copy;
* known answers for `wulff_level_chain_winding` on a strip refinement of the unit-square chain (`wulff_strip_refinement_exists`): the level-1
  chain has winding number `1` at the centre and the level-2 chain `0`; non-vacuity of `wulff_level_chain_balanced`
  (the level-1 chain is balanced) and `wulff_level_chains_subperm` on the same refinement;
* `wulff_walk_winding_sq_le` and `wulff_walk_hull_floor` on the square walk, now without level-chain hypotheses:
  `2 ∫ w² ≤ Q(x) = 8` and the floor `8 − (8 − 8)/2 ≤ 2|K|`; non-vacuity of `wulff_walk_hull_stable` (uniform
  constant, `Q < 3S`), whose floor conclusion is checked on the square walk.
-/

set_option autoImplicit false

open Real MeasureTheory Filter Topology

namespace Coelestis.Surface.WulffLevelStripsTest

open Coelestis.Surface Coelestis.Surface.WulffRunFreeStabilityTest
  Coelestis.Surface.WulffHullAreaGapTest Coelestis.Surface.WulffWindingNumberTest
  Coelestis.Surface.WulffLevelChainsTest

/-- Known answers: a rightward segment has orientation `−1`, an upward and a leftward one `+1`. -/
example : wulffSegDir (((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ))) = -1 ∧
    wulffSegDir (((1 : ℝ), (0 : ℝ)), ((1 : ℝ), (1 : ℝ))) = 1 ∧
    wulffSegDir (((1 : ℝ), (1 : ℝ)), ((0 : ℝ), (1 : ℝ))) = 1 := by
  norm_num [wulffSegDir]

/-- Known answer: two copies and one reversed copy give net multiplicity `1`. -/
example : wulffSegNet [(((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ))),
    (((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ))), (((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ)))]
    (((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ))) = 1 := by
  norm_num [wulffSegNet, List.count_cons]

/-- Known answers for `wulff_level_chain_winding` and non-vacuity of `wulff_level_chain_balanced`, `wulff_level_chains_subperm` on a strip refinement of the
unit-square chain: at the centre the level-1 chain winds once and the level-2 chain not at all;
the level-1 chain is balanced; the levels `1, 0` use each piece at most once. -/
example : ∃ tss : List (List ℝ),
    wulffChainWinding (wulffLevelChain (wulffChainSplit (wulffPathChain unitSq) tss) 1)
      (1 / 2, 1 / 2) = 1 ∧
    wulffChainWinding (wulffLevelChain (wulffChainSplit (wulffPathChain unitSq) tss) 2)
      (1 / 2, 1 / 2) = 0 ∧
    WulffChainBalanced (wulffLevelChain (wulffChainSplit (wulffPathChain unitSq) tss) 1) ∧
    ((List.range 1).flatMap fun j : ℕ =>
      wulffLevelChain (wulffChainSplit (wulffPathChain unitSq) tss) ((j : ℤ) + 1) ++
        wulffLevelChain (wulffChainSplit (wulffPathChain unitSq) tss) (-(j : ℤ))).Subperm
      (wulffChainSplit (wulffPathChain unitSq) tss) := by
  obtain ⟨tss, htss, href⟩ := wulff_strip_refinement_exists (wulffPathChain unitSq)
  have hw : wulffChainWinding (wulffChainSplit (wulffPathChain unitSq) tss) (1 / 2, 1 / 2) = 1 := by
    rw [(wulff_chain_split_eq ∅ _ tss htss).1]
    norm_num [unitSq, wulffChainWinding, wulffPathChain, wulffEdgeCrossing, wulffEdgeHeight]
  refine ⟨tss, ?_, ?_, wulff_level_chain_balanced _ href (wls_split_balanced _ _ unitSq_balanced) 1,
    wulff_level_chains_subperm _ 1⟩
  · rw [wulff_level_chain_winding _ href, hw]; norm_num
  · rw [wulff_level_chain_winding _ href, hw]; norm_num

/-- `wulff_walk_winding_sq_le` on the square walk, with no level-chain hypotheses: `2 ∫ w² ≤ Q(x) = 8`. -/
example : 2 * (∫ p, (wulffWinding (wulffWalkVerts (0, 0) sqWalk) p : ℝ) ^ 2) ≤ 8 := by
  have h := wulff_walk_winding_sq_le (0, 0) sqT sqWalk sq_angles sq_nonneg sq_dirs sq_lengths
    sq_closed (by rw [sq_Q]; norm_num)
  rw [sq_Q] at h
  exact h

/-- `wulff_walk_hull_floor` on the square walk: the floor `S − δ/2 = 8 ≤ 2|K|`. -/
example : 8 - (8 - 8) / 2 ≤
    2 * (volume (convexHull ℝ {u | u ∈ wulffWalkVerts (0, 0) sqWalk})).toReal := by
  have h := wulff_walk_hull_floor (0, 0) sqT sqWalk sq_angles sq_nonneg sq_dirs sq_lengths
    sq_closed (by rw [sq_Q]; norm_num)
  rw [sq_walk_area, sq_Q] at h
  exact h

/-- Non-vacuity of `wulff_walk_hull_stable` on the square walk (`Q = 8 < 24 = 3S`): the floor conclusion. -/
example : 8 - (8 - 8) / 2 ≤
    2 * (volume (convexHull ℝ {u | u ∈ wulffWalkVerts (0, 0) sqWalk})).toReal := by
  obtain ⟨C, -, h⟩ := wulff_walk_hull_stable (sqT.map Prod.fst) sq_angles 2 8 (by norm_num)
  have := (h sqT rfl sq_box (by rw [sq_Q]) (0, 0) (0, 0) sqWalk sq_nonneg sq_dirs sq_lengths
    sq_closed (by rw [sq_walk_area]; norm_num) (by rw [sq_walk_area, sq_Q]; norm_num)).1
  rw [sq_walk_area, sq_Q] at this
  exact this

end Coelestis.Surface.WulffLevelStripsTest
