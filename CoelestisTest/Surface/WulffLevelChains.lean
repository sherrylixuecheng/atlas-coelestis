import Coelestis.Surface.WulffLevelChains
import CoelestisTest.Surface.WulffWindingNumber

/-!
# Tests for SF-09 · chains of segments, splitting, Euler decomposition and level chains

Fixtures: the unit square `[(0,0), (1,0), (1,1), (0,1), (0,0)]` (counterclockwise), the `2 × 2`
square walk `sqWalk` and the facet list `sqT` of the round-20/22/23 tests (`S = Q = 8`).
Checks:
* known answers: splitting the segment `(0,0) → (2,2)` at `t = 1/2` gives the two halves; the
  shoelace sum of the unit-square chain is `2`, and that of the chain of two disjoint unit squares
  is `4`, so (`wulff_chain_winding_integral`) `2 ∫ w = 2` and `4`; a single segment is not balanced;
* known answers for the jump lemma (`wulff_winding_jump`): across the bottom edge of the unit square
  (horizontal, `(0,0) → (1,0)`) and across its right edge (vertical, `(1,0) → (1,1)`) the winding
  number jumps by `1 − 0 = 1` from right to left;
* non-vacuity: the split parameters `[1/2]` are admissible (`wulff_chain_split_eq` applies); the Euler
  decomposition (`wulff_chain_euler_decomposition`) applies to the unit-square chain; the Wulff inequality for balanced
  chains (`wulff_chain_energy_sq`) applies with the `2 × 2` square as Wulff shape (first vertex `0`, so `0 ∈ W`);
  and the level-chain criterion (`wulff_walk_winding_sq_le_of_level_chains`) applies to the square walk with `Γ⁺₀` its own chain and
  all other level chains empty, giving `2 ∫ w² ≤ Q(x) = 8` and the hull floor `8 ≤ 2|K|`.
-/

set_option autoImplicit false

open Real MeasureTheory Filter Topology

namespace Coelestis.Surface.WulffLevelChainsTest

open Coelestis.Surface Coelestis.Surface.WulffRunFreeStabilityTest
  Coelestis.Surface.WulffHullAreaGapTest Coelestis.Surface.WulffWindingNumberTest

/-- Known answer: splitting `(0,0) → (2,2)` at `t = 1/2`. -/
example : wulffSegSplit (0, 0) (2, 2) [1 / 2] = [((0, 0), (1, 1)), ((1, 1), (2, 2))] := by
  norm_num [wulffSegSplit, wulffPathChain]

/-- Non-vacuity of `wulff_chain_split_eq`: the parameters `[1/2]` are admissible, and splitting the unit-square
chain at them leaves its shoelace sum `2` unchanged. -/
example : wulffChainShoelace (wulffChainSplit (wulffPathChain unitSq) [[1 / 2]]) = 2 := by
  rw [(wulff_chain_split_eq ∅ _ [[1 / 2]] (by norm_num)).2.1]
  norm_num [unitSq, wulffChainShoelace, wulffPathChain, wulffPolyCross]

/-- Known answer: a single segment is not a balanced chain. -/
example : ¬ WulffChainBalanced [(((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ)))] := by
  simp [WulffChainBalanced]

theorem unitSq_balanced : WulffChainBalanced (wulffPathChain unitSq) :=
  wulff_path_chain_balanced (0, 0) _ unitSq_closed

/-- Non-vacuity of `wulff_chain_euler_decomposition` on the unit-square chain. -/
example : ∃ Cs : List ((ℝ × ℝ) × List (ℝ × ℝ)), (∀ C ∈ Cs, C.2.getLastD C.1 = C.1) ∧
    (wulffPathChain unitSq).Perm (Cs.flatMap fun C => wulffPathChain (C.1 :: C.2)) :=
  wulff_chain_euler_decomposition _ unitSq_balanced

/-- Known answer for `wulff_chain_winding_integral`: `2 ∫ w = 2` for the unit-square chain. -/
example : 2 * ∫ p, (wulffChainWinding (wulffPathChain unitSq) p : ℝ) = 2 := by
  rw [(wulff_chain_winding_integral _ unitSq_balanced).2]
  norm_num [unitSq, wulffChainShoelace, wulffPathChain, wulffPolyCross]

/-- Known answer for `wulff_chain_winding_integral`: the chain of two disjoint unit squares (a balanced chain that is not
the chain of one path) has `2 ∫ w = 4`. -/
example : 2 * ∫ p, (wulffChainWinding (wulffPathChain unitSq ++
    wulffPathChain [(2, 0), (3, 0), (3, 1), (2, 1), (2, 0)]) p : ℝ) = 4 := by
  have hb2 : WulffChainBalanced (wulffPathChain [(2, 0), (3, 0), (3, 1), (2, 1), (2, 0)]) :=
    wulff_path_chain_balanced (2, 0) _ (by simp)
  have hb : WulffChainBalanced (wulffPathChain unitSq ++
      wulffPathChain [(2, 0), (3, 0), (3, 1), (2, 1), (2, 0)]) := by
    have hb1 := unitSq_balanced
    unfold WulffChainBalanced at hb1 hb2 ⊢
    simp only [List.map_append]
    exact hb1.append hb2
  rw [(wulff_chain_winding_integral _ hb).2]
  norm_num [unitSq, wulffChainShoelace, wulffPathChain, wulffPolyCross]

/-- The `2 × 2` square, first vertex `0`, contains the origin. -/
theorem sq_zero_mem : (0 : ℝ × ℝ) ∈ wulffPolyHalfPlanes (0, 0) sqT := by
  rw [wulff_halfplanes_eq_convexHull (0, 0) sqT sq_angles sq_ynonneg sq_ysum]
  exact subset_convexHull ℝ _ (wlc_mem_verts (0, 0) sqT)

/-- Non-vacuity of `wulff_chain_energy_sq`: the unit-square chain against the `2 × 2` square
(`|S| · 2|W| = 2 · 8 ≤ E²`). -/
example : |wulffChainShoelace (wulffPathChain unitSq)| * 8 ≤
    wulffChainEnergy (wulffPolyHalfPlanes (0, 0) sqT) (wulffPathChain unitSq) ^ 2 := by
  have h := (wulff_chain_energy_sq (0, 0) (0, 0) sqT sq_angles sq_ynonneg sq_ysum
    (by rw [sq_areaY]; norm_num) sq_zero_mem _ unitSq_balanced).2
  rw [sq_areaY] at h
  exact h

/-- Known answer for `wulff_winding_jump`: across the bottom edge `(0,0) → (1,0)` of the unit square at
`(1/2, 0)` the winding number jumps by `1`. -/
example : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    wulffWinding unitSq ((1 / 2, 0) + δ • ((0 : ℝ), (1 : ℝ))) -
      wulffWinding unitSq ((1 / 2, 0) - δ • ((0 : ℝ), (1 : ℝ))) = 1 := by
  have h := wulff_winding_jump (0, 0) [(1, 0), (1, 1), (0, 1), (0, 0)] unitSq_closed (0, 0) (1, 0)
    (1 / 2, 0) (by norm_num) ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
    (by
      intro e he hm
      simp only [wulffPathChain, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
        List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · left; rfl
      · exfalso; obtain ⟨s, t, hs, ht, hst, h⟩ := hm
        have := congrArg Prod.fst h; simp at this; linarith
      · exfalso; obtain ⟨s, t, hs, ht, hst, h⟩ := hm
        have := congrArg Prod.snd h; simp at this; linarith
      · exfalso; obtain ⟨s, t, hs, ht, hst, h⟩ := hm
        have := congrArg Prod.fst h; simp at this)
  have hn : ((((0 : ℝ), (0 : ℝ)).2 - ((1 : ℝ), (0 : ℝ)).2, ((1 : ℝ), (0 : ℝ)).1 -
      ((0 : ℝ), (0 : ℝ)).1) : ℝ × ℝ) = ((0 : ℝ), (1 : ℝ)) := by norm_num
  rw [hn] at h
  filter_upwards [h] with δ hδ
  refine hδ.trans ?_
  norm_num [wulffPathChain, List.count_cons]

/-- Known answer for `wulff_winding_jump` on a vertical piece: across the right edge `(1,0) → (1,1)` of the
unit square at `(1, 1/2)` the winding number jumps by `1` (from right to left). -/
example : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    wulffWinding unitSq ((1, 1 / 2) + δ • ((-1 : ℝ), (0 : ℝ))) -
      wulffWinding unitSq ((1, 1 / 2) - δ • ((-1 : ℝ), (0 : ℝ))) = 1 := by
  have h := wulff_winding_jump (0, 0) [(1, 0), (1, 1), (0, 1), (0, 0)] unitSq_closed (1, 0) (1, 1)
    (1, 1 / 2) (by norm_num) ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
    (by
      intro e he hm
      simp only [wulffPathChain, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
        List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exfalso; obtain ⟨s, t, hs, ht, hst, h⟩ := hm
        have := congrArg Prod.snd h; simp at this
      · left; rfl
      · exfalso; obtain ⟨s, t, hs, ht, hst, h⟩ := hm
        have := congrArg Prod.snd h; simp at this; linarith
      · exfalso; obtain ⟨s, t, hs, ht, hst, h⟩ := hm
        have := congrArg Prod.fst h; simp at this)
  have hn : ((((1 : ℝ), (0 : ℝ)).2 - ((1 : ℝ), (1 : ℝ)).2, ((1 : ℝ), (1 : ℝ)).1 -
      ((1 : ℝ), (0 : ℝ)).1) : ℝ × ℝ) = ((-1 : ℝ), (0 : ℝ)) := by norm_num
  rw [hn] at h
  filter_upwards [h] with δ hδ
  refine hδ.trans ?_
  norm_num [wulffPathChain, List.count_cons]

/-! ### The square walk: level chains -/

theorem sq_chain_balanced :
    WulffChainBalanced (wulffPathChain (wulffWalkVerts (0, 0) sqWalk)) := by
  rw [sq_vertsW]; exact wulff_path_chain_balanced (0, 0) _ (by simp)

/-- The level chains of the square walk: `Γ⁺₀` is the chain of the walk, the others are empty. -/
noncomputable def sqLevel (j : ℕ) : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
  if j = 0 then wulffPathChain (wulffWalkVerts (0, 0) sqWalk) else []

theorem sqLevel_zero : sqLevel 0 = wulffPathChain (wulffWalkVerts (0, 0) sqWalk) := by
  simp [sqLevel]

theorem sqLevel_pos (j : ℕ) (hj : j ≠ 0) : sqLevel j = [] := by
  simp [sqLevel, hj]

theorem sq_wind01 (p : ℝ × ℝ) : wulffWinding (wulffWalkVerts (0, 0) sqWalk) p = 0 ∨
    wulffWinding (wulffWalkVerts (0, 0) sqWalk) p = 1 := by
  rw [sq_vertsW]; exact sq_wind_01 p

/-- Non-vacuity of `wulff_walk_winding_sq_le_of_level_chains` on the square walk: `Γ⁺₀` is the chain of the walk, all other level
chains are empty, no splitting. Conclusion `2 ∫ w² ≤ Q(x) = 8`. -/
example : 2 * (∫ p, (wulffWinding (wulffWalkVerts (0, 0) sqWalk) p : ℝ) ^ 2) ≤ 8 := by
  have hbal : ∀ j < sqWalk.length, WulffChainBalanced (sqLevel j) ∧
      WulffChainBalanced ([] : List ((ℝ × ℝ) × (ℝ × ℝ))) := by
    intro j _
    refine ⟨?_, by simp [WulffChainBalanced]⟩
    by_cases hj : j = 0
    · rw [hj, sqLevel_zero]; exact sq_chain_balanced
    · rw [sqLevel_pos j hj]; simp [WulffChainBalanced]
  have hlev : ∀ j < sqWalk.length,
      (∀ᵐ p, wulffChainWinding (sqLevel j) p =
        if (j : ℤ) + 1 ≤ wulffWinding (wulffWalkVerts (0, 0) sqWalk) p then 1 else 0) ∧
      (∀ᵐ p, wulffChainWinding ([] : List ((ℝ × ℝ) × (ℝ × ℝ))) p =
        if wulffWinding (wulffWalkVerts (0, 0) sqWalk) p ≤ -((j : ℤ) + 1) then -1 else 0) := by
    intro j _
    refine ⟨Eventually.of_forall fun p => ?_, Eventually.of_forall fun p => ?_⟩
    · by_cases hj : j = 0
      · rw [hj, sqLevel_zero]
        show wulffWinding (wulffWalkVerts (0, 0) sqWalk) p = _
        rcases sq_wind01 p with h | h <;> rw [h] <;> norm_num
      · rw [sqLevel_pos j hj]
        simp only [wulffChainWinding, List.map_nil, List.sum_nil]
        rcases sq_wind01 p with h | h <;> rw [h] <;> split_ifs <;> omega
    · simp only [wulffChainWinding, List.map_nil, List.sum_nil]
      rcases sq_wind01 p with h | h <;> rw [h] <;> split_ifs <;> omega
  have hsub : ((List.range sqWalk.length).flatMap fun j =>
      sqLevel j ++ ([] : List ((ℝ × ℝ) × (ℝ × ℝ)))).Subperm
      (wulffChainSplit (wulffPathChain (wulffWalkVerts (0, 0) sqWalk)) []) := by
    have e1 : ((List.range sqWalk.length).flatMap fun j =>
        sqLevel j ++ ([] : List ((ℝ × ℝ) × (ℝ × ℝ)))) =
        wulffPathChain (wulffWalkVerts (0, 0) sqWalk) := by
      have hl : sqWalk.length = 4 := rfl
      rw [hl]
      simp [List.range_succ, sqLevel_zero, sqLevel_pos]
    have e2 : wulffChainSplit (wulffPathChain (wulffWalkVerts (0, 0) sqWalk)) [] =
        wulffPathChain (wulffWalkVerts (0, 0) sqWalk) := by
      rw [sq_vertsW]; rfl
    rw [e1, e2]
  have h := wulff_walk_winding_sq_le_of_level_chains (0, 0) sqT sqWalk sq_angles sq_nonneg sq_dirs
    sq_lengths sq_closed (by rw [sq_Q]; norm_num) [] (by simp) sqLevel (fun _ => []) hbal hlev hsub
  rw [sq_Q] at h
  exact h

end Coelestis.Surface.WulffLevelChainsTest
