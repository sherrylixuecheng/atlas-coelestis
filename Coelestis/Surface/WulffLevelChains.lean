import Coelestis.Surface.WulffWindingNumber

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
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

open Set MeasureTheory Filter Topology Pointwise

/-! ### Chains of oriented segments (contract definitions) -/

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

/-! ### Elementary chain identities -/

theorem wlc_path_cons2 (x y : ℝ × ℝ) (l : List (ℝ × ℝ)) :
    wulffPathChain (x :: y :: l) = (x, y) :: wulffPathChain (y :: l) := rfl

theorem wlc_winding_append (Γ Δ : List ((ℝ × ℝ) × (ℝ × ℝ))) (p : ℝ × ℝ) :
    wulffChainWinding (Γ ++ Δ) p = wulffChainWinding Γ p + wulffChainWinding Δ p := by
  simp [wulffChainWinding, List.map_append, List.sum_append]

theorem wlc_shoelace_append (Γ Δ : List ((ℝ × ℝ) × (ℝ × ℝ))) :
    wulffChainShoelace (Γ ++ Δ) = wulffChainShoelace Γ + wulffChainShoelace Δ := by
  simp [wulffChainShoelace, List.map_append, List.sum_append]

theorem wlc_energy_append (W : Set (ℝ × ℝ)) (Γ Δ : List ((ℝ × ℝ) × (ℝ × ℝ))) :
    wulffChainEnergy W (Γ ++ Δ) = wulffChainEnergy W Γ + wulffChainEnergy W Δ := by
  simp [wulffChainEnergy, List.map_append, List.sum_append]

/-- `h_W(r u) = r h_W(u)` for `r ≥ 0`. -/
theorem wlc_supp_smul (W : Set (ℝ × ℝ)) (u : ℝ × ℝ) (r : ℝ) (hr : 0 ≤ r) :
    wulffSetSupportVec W (r • u) = r * wulffSetSupportVec W u := by
  unfold wulffSetSupportVec
  have h : (fun p => wulffPolyCross p (r • u)) = (fun x => r • x) ∘ (fun p => wulffPolyCross p u) := by
    funext p
    simp only [Function.comp, wulffPolyCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [h, Set.image_comp, Set.image_smul, Real.sSup_smul_of_nonneg hr, smul_eq_mul]

/-! ### Splitting segments at collinear points (`wulff_chain_split_eq`) -/

theorem wlc_param_fst (a b : ℝ × ℝ) (t : ℝ) : (a + t • (b - a)).1 = a.1 + t * (b.1 - a.1) := by
  simp

theorem wlc_cross_param (a b p : ℝ × ℝ) (t t' : ℝ) :
    wulffEdgeCrossing (a + t • (b - a)) (a + t' • (b - a)) p =
      ((if a.1 + t' * (b.1 - a.1) ≤ p.1 then 1 else 0) -
          (if a.1 + t * (b.1 - a.1) ≤ p.1 then 1 else 0)) *
        (if a.1 = b.1 then 0 else if p.2 < wulffEdgeHeight a b p.1 then 1 else 0) := by
  unfold wulffEdgeCrossing
  rw [wlc_param_fst, wlc_param_fst]
  by_cases hab : a.1 = b.1
  · simp [hab]
  · by_cases htt : t = t'
    · subst htt; simp
    · have hh : wulffEdgeHeight (a + t • (b - a)) (a + t' • (b - a)) p.1 =
          wulffEdgeHeight a b p.1 := by
        unfold wulffEdgeHeight
        have h1 : b.1 - a.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
        have h2 : t' - t ≠ 0 := sub_ne_zero.2 (Ne.symm htt)
        have e1 : (a + t' • (b - a)).1 - (a + t • (b - a)).1 = (t' - t) * (b.1 - a.1) := by
          simp; ring
        have e2 : (a + t' • (b - a)).2 - (a + t • (b - a)).2 = (t' - t) * (b.2 - a.2) := by
          simp; ring
        rw [e1, e2]
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
          Prod.snd_sub, smul_eq_mul]
        field_simp
        ring
      rw [hh]
      simp [hab]

theorem wlc_split_cross (a b p : ℝ × ℝ) : ∀ (s : ℝ) (ts : List ℝ),
    ((wulffPathChain ((s :: (ts ++ [1])).map fun t => a + t • (b - a))).map
      fun e => wulffEdgeCrossing e.1 e.2 p).sum =
      wulffEdgeCrossing (a + s • (b - a)) (a + (1 : ℝ) • (b - a)) p
  | s, [] => by simp [wulffPathChain]
  | s, t :: ts => by
    have ih := wlc_split_cross a b p t ts
    simp only [List.cons_append, List.map_cons] at ih ⊢
    rw [wlc_path_cons2, List.map_cons, List.sum_cons, ih, wlc_cross_param, wlc_cross_param,
      wlc_cross_param]
    ring

theorem wlc_cross_pts (a b : ℝ × ℝ) (t t' : ℝ) :
    wulffPolyCross (a + t • (b - a)) (a + t' • (b - a)) = (t' - t) * wulffPolyCross a b := by
  simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  ring

theorem wlc_split_shoelace (a b : ℝ × ℝ) : ∀ (s : ℝ) (ts : List ℝ),
    ((wulffPathChain ((s :: (ts ++ [1])).map fun t => a + t • (b - a))).map
      fun e => wulffPolyCross e.1 e.2).sum = (1 - s) * wulffPolyCross a b
  | s, [] => by
    simp only [List.nil_append, List.map_cons, List.map_nil, wlc_path_cons2]
    simp only [wulffPathChain, List.tail_cons, List.zip_nil_right, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    rw [wlc_cross_pts]
  | s, t :: ts => by
    have ih := wlc_split_shoelace a b t ts
    simp only [List.cons_append, List.map_cons] at ih ⊢
    rw [wlc_path_cons2, List.map_cons, List.sum_cons, ih, wlc_cross_pts]
    ring

theorem wlc_pts_sub (a b : ℝ × ℝ) (t t' : ℝ) :
    (a + t' • (b - a)) - (a + t • (b - a)) = (t' - t) • (b - a) := by
  rw [add_sub_add_left_eq_sub, ← sub_smul]

theorem wlc_split_energy (W : Set (ℝ × ℝ)) (a b : ℝ × ℝ) : ∀ (s : ℝ) (ts : List ℝ),
    (s :: (ts ++ [1])).Pairwise (· ≤ ·) →
    ((wulffPathChain ((s :: (ts ++ [1])).map fun t => a + t • (b - a))).map
      fun e => wulffSetSupportVec W (e.2 - e.1)).sum = (1 - s) * wulffSetSupportVec W (b - a)
  | s, [], h => by
    have hs : s ≤ 1 := List.rel_of_pairwise_cons h (by simp)
    simp only [List.nil_append, List.map_cons, List.map_nil, wlc_path_cons2]
    simp only [wulffPathChain, List.tail_cons, List.zip_nil_right, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    rw [wlc_pts_sub, wlc_supp_smul W _ _ (by linarith)]
  | s, t :: ts, h => by
    have hst : s ≤ t := List.rel_of_pairwise_cons h (by simp)
    have h' : (t :: (ts ++ [1])).Pairwise (· ≤ ·) := by
      have := (List.pairwise_cons.1 h).2
      simpa using this
    have ih := wlc_split_energy W a b t ts h'
    simp only [List.cons_append, List.map_cons] at ih ⊢
    rw [wlc_path_cons2, List.map_cons, List.sum_cons, ih, wlc_pts_sub,
      wlc_supp_smul W _ _ (by linarith)]
    ring

theorem wlc_segSplit_eq (a b : ℝ × ℝ) (ts : List ℝ) :
    wulffSegSplit a b ts = wulffPathChain ((0 :: (ts ++ [1])).map fun t => a + t • (b - a)) := by
  simp [wulffSegSplit, List.map_append]

theorem wlc_segSplit (W : Set (ℝ × ℝ)) (p a b : ℝ × ℝ) (ts : List ℝ)
    (hts : (0 :: (ts ++ [1])).Pairwise (· ≤ ·)) :
    wulffChainWinding (wulffSegSplit a b ts) p = wulffEdgeCrossing a b p ∧
      wulffChainShoelace (wulffSegSplit a b ts) = wulffPolyCross a b ∧
      wulffChainEnergy W (wulffSegSplit a b ts) = wulffSetSupportVec W (b - a) := by
  rw [wlc_segSplit_eq]
  unfold wulffChainWinding wulffChainShoelace wulffChainEnergy
  rw [wlc_split_cross, wlc_split_shoelace, wlc_split_energy W a b 0 ts hts]
  simp

/-- **Splitting a chain at collinear points (`wulff_chain_split_eq`).** Splitting each segment `a → b` of a
chain at points `a + tᵢ (b − a)` with `0 ≤ t₁ ≤ ⋯ ≤ tₘ ≤ 1` leaves the winding number (at every
point), the shoelace sum and the anisotropic energy (for every `W`) unchanged. -/
theorem wulff_chain_split_eq (W : Set (ℝ × ℝ)) : ∀ (Γ : List ((ℝ × ℝ) × (ℝ × ℝ)))
    (tss : List (List ℝ)), (∀ ts ∈ tss, (0 :: (ts ++ [1])).Pairwise (· ≤ ·)) →
    (∀ p, wulffChainWinding (wulffChainSplit Γ tss) p = wulffChainWinding Γ p) ∧
      wulffChainShoelace (wulffChainSplit Γ tss) = wulffChainShoelace Γ ∧
      wulffChainEnergy W (wulffChainSplit Γ tss) = wulffChainEnergy W Γ
  | [], _, _ => by simp [wulffChainSplit]
  | s :: Γ, [], _ => by simp [wulffChainSplit]
  | s :: Γ, ts :: tss, h => by
    obtain ⟨h1, h2, h3⟩ := wulff_chain_split_eq W Γ tss fun ts' h' => h ts' (List.mem_cons_of_mem _ h')
    have hs := fun p => wlc_segSplit W p s.1 s.2 ts (h ts List.mem_cons_self)
    simp only [wulffChainSplit]
    refine ⟨fun p => ?_, ?_, ?_⟩
    · rw [wlc_winding_append, h1, (hs p).1]
      simp [wulffChainWinding]
    · rw [wlc_shoelace_append, h2, (hs 0).2.1]
      simp [wulffChainShoelace]
    · rw [wlc_energy_append, h3, (hs 0).2.2]
      simp [wulffChainEnergy]

/-! ### Euler decomposition of a balanced chain (`wulff_chain_euler_decomposition`) -/

theorem wlc_path_exists {α : Type*} [DecidableEq α] : ∀ (n : ℕ) (Γ : List (α × α)) (a b : α),
    Γ.length ≤ n → ((Γ.map Prod.fst) ++ [a]).Perm ((Γ.map Prod.snd) ++ [b]) →
    ∃ (vs : List α) (R : List (α × α)), vs.getLastD b = a ∧
      Γ.Perm ((b :: vs).zip vs ++ R) ∧ (R.map Prod.fst).Perm (R.map Prod.snd)
  | n, Γ, a, b, hn, hp => by
    by_cases hba : b = a
    · subst hba
      exact ⟨[], Γ, rfl, by simp, (List.perm_append_right_iff _).1 hp⟩
    · have hb : b ∈ Γ.map Prod.fst := by
        have h1 : b ∈ (Γ.map Prod.fst) ++ [a] := hp.symm.subset (by simp)
        simpa [hba] using h1
      obtain ⟨e, he, heb⟩ := List.mem_map.1 hb
      cases n with
      | zero =>
        have : Γ = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst this; simp at he
      | succ n =>
        have hperm : Γ.Perm (e :: Γ.erase e) := List.perm_cons_erase he
        have hlen : (Γ.erase e).length ≤ n := by
          rw [List.length_erase_of_mem he]; omega
        have hp' : (((Γ.erase e).map Prod.fst) ++ [a]).Perm
            (((Γ.erase e).map Prod.snd) ++ [e.2]) := by
          have h1 : (b :: ((Γ.erase e).map Prod.fst ++ [a])).Perm
              (b :: ((Γ.erase e).map Prod.snd ++ [e.2])) := by
            have q1 : (b :: ((Γ.erase e).map Prod.fst ++ [a])).Perm (Γ.map Prod.fst ++ [a]) := by
              have := ((hperm.map Prod.fst).append_right [a]).symm
              simpa [heb] using this
            have q2 : (Γ.map Prod.snd ++ [b]).Perm (e.2 :: ((Γ.erase e).map Prod.snd ++ [b])) := by
              have := (hperm.map Prod.snd).append_right [b]
              simpa using this
            have q3 : (e.2 :: ((Γ.erase e).map Prod.snd ++ [b])).Perm
                (b :: ((Γ.erase e).map Prod.snd ++ [e.2])) := by
              refine ((List.perm_append_singleton _ _).cons _).trans ?_
              refine (List.Perm.swap _ _ _).trans ?_
              exact ((List.perm_append_singleton _ _).symm.cons _)
            exact q1.trans (hp.trans (q2.trans q3))
          exact h1.cons_inv
        obtain ⟨vs, R, hl, hΓ, hR⟩ := wlc_path_exists n (Γ.erase e) a e.2 hlen hp'
        refine ⟨e.2 :: vs, R, by rw [List.getLastD_cons]; exact hl, ?_, hR⟩
        have he' : e = (b, e.2) := Prod.ext heb rfl
        refine hperm.trans ?_
        rw [List.zip_cons_cons, List.cons_append, ← he']
        exact hΓ.cons e

theorem wlc_euler_aux {α : Type*} [DecidableEq α] : ∀ (n : ℕ) (Γ : List (α × α)),
    Γ.length ≤ n → (Γ.map Prod.fst).Perm (Γ.map Prod.snd) →
    ∃ Cs : List (α × List α), (∀ C ∈ Cs, C.2.getLastD C.1 = C.1) ∧
      Γ.Perm (Cs.flatMap fun C => (C.1 :: C.2).zip C.2)
  | _, [], _, _ => ⟨[], by simp, by simp⟩
  | 0, _ :: _, hn, _ => by simp at hn
  | n + 1, e :: Γ, hn, hb => by
    have hp : ((Γ.map Prod.fst) ++ [e.1]).Perm ((Γ.map Prod.snd) ++ [e.2]) := by
      refine (List.perm_append_singleton _ _).trans ?_
      refine List.Perm.trans ?_ (List.perm_append_singleton _ _).symm
      simpa using hb
    obtain ⟨vs, R, hl, hΓ, hR⟩ := wlc_path_exists Γ.length Γ e.1 e.2 le_rfl hp
    have hRlen : R.length ≤ n := by
      have := hΓ.length_eq
      simp only [List.length_append] at this
      simp only [List.length_cons] at hn
      omega
    obtain ⟨Cs, hcl, hperm⟩ := wlc_euler_aux n R hRlen hR
    refine ⟨(e.1, e.2 :: vs) :: Cs, ?_, ?_⟩
    · intro C hC
      rcases List.mem_cons.1 hC with rfl | hC
      · show (e.2 :: vs).getLastD e.1 = e.1
        rw [List.getLastD_cons]; exact hl
      · exact hcl C hC
    · rw [List.flatMap_cons]
      show (e :: Γ).Perm ((e.1, e.2) :: ((e.2 :: vs).zip vs) ++ Cs.flatMap _)
      rw [List.cons_append]
      exact (hΓ.trans (List.Perm.append_left _ hperm)).cons e

/-- **Euler decomposition (`wulff_chain_euler_decomposition`).** A balanced chain is, up to the order of its segments, the
union of the chains of finitely many closed paths `C.1 :: C.2` (last point equal to the first). -/
theorem wulff_chain_euler_decomposition (Γ : List ((ℝ × ℝ) × (ℝ × ℝ)))
    (hΓ : WulffChainBalanced Γ) :
    ∃ Cs : List ((ℝ × ℝ) × List (ℝ × ℝ)), (∀ C ∈ Cs, C.2.getLastD C.1 = C.1) ∧
      Γ.Perm (Cs.flatMap fun C => wulffPathChain (C.1 :: C.2)) := by
  classical
  exact wlc_euler_aux Γ.length Γ le_rfl hΓ

theorem wlc_path_balanced_aux : ∀ (a : ℝ × ℝ) (vs : List (ℝ × ℝ)),
    ((wulffPathChain (a :: vs)).map Prod.fst ++ [vs.getLastD a]).Perm
      (a :: (wulffPathChain (a :: vs)).map Prod.snd)
  | a, [] => by simp [wulffPathChain]
  | a, b :: vs => by
    have ih := wlc_path_balanced_aux b vs
    rw [wlc_path_cons2, List.map_cons, List.map_cons, List.cons_append, List.getLastD_cons]
    exact ih.cons a

/-- The chain of a closed path is balanced. -/
theorem wulff_path_chain_balanced (a : ℝ × ℝ) (vs : List (ℝ × ℝ)) (hcl : vs.getLastD a = a) :
    WulffChainBalanced (wulffPathChain (a :: vs)) := by
  have h := wlc_path_balanced_aux a vs
  rw [hcl] at h
  exact (List.perm_append_right_iff [a]).1 (h.trans (List.perm_append_singleton _ _).symm)

theorem wlc_sum_perm_flatMap {M : Type*} [AddCommMonoid M] (f : (ℝ × ℝ) × (ℝ × ℝ) → M)
    (Γ : List ((ℝ × ℝ) × (ℝ × ℝ))) (Cs : List ((ℝ × ℝ) × List (ℝ × ℝ)))
    (h : Γ.Perm (Cs.flatMap fun C => wulffPathChain (C.1 :: C.2))) :
    (Γ.map f).sum = (Cs.map fun C => ((wulffPathChain (C.1 :: C.2)).map f).sum).sum := by
  rw [(h.map f).sum_eq]
  clear h
  induction Cs with
  | nil => simp
  | cons C Cs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-! ### Shoelace formula for balanced chains (`wulff_chain_winding_integral`) -/

/-- **Shoelace formula for balanced chains (`wulff_chain_winding_integral`).** For a balanced chain the winding number
is integrable and `2 ∫ w = ∑ a × b`. -/
theorem wulff_chain_winding_integral (Γ : List ((ℝ × ℝ) × (ℝ × ℝ)))
    (hΓ : WulffChainBalanced Γ) :
    Integrable (fun p => (wulffChainWinding Γ p : ℝ)) ∧
      2 * ∫ p, (wulffChainWinding Γ p : ℝ) = wulffChainShoelace Γ := by
  obtain ⟨Cs, hcl, hperm⟩ := wulff_chain_euler_decomposition Γ hΓ
  have hw : ∀ p, wulffChainWinding Γ p =
      (Cs.map fun C => wulffWinding (C.1 :: C.2) p).sum := fun p =>
    wlc_sum_perm_flatMap (fun s => wulffEdgeCrossing s.1 s.2 p) Γ Cs hperm
  have hs : wulffChainShoelace Γ =
      (Cs.map fun C => wulffChainShoelace (wulffPathChain (C.1 :: C.2))).sum :=
    wlc_sum_perm_flatMap (fun s => wulffPolyCross s.1 s.2) Γ Cs hperm
  simp_rw [hw]
  rw [hs]
  clear hw hs hperm
  induction Cs with
  | nil => simp
  | cons C Cs ih =>
    obtain ⟨hi, hv⟩ := wulff_winding_integral C.1 C.2 (hcl C List.mem_cons_self)
    obtain ⟨hi', hv'⟩ := ih fun C' h' => hcl C' (List.mem_cons_of_mem _ h')
    simp only [List.map_cons, List.sum_cons, Int.cast_add]
    refine ⟨hi.add hi', ?_⟩
    rw [integral_add hi hi', mul_add, hv', hv]
    simp only [wulffChainShoelace, wulffPathChain, List.tail_cons]
    ring

/-! ### Wulff inequality for balanced chains (`wulff_chain_energy_sq`) -/

theorem wlc_polar (u : ℝ × ℝ) : ∃ e : ℝ × ℝ, 0 ≤ e.2 ∧ wulffWalkVec e = u := by
  by_cases hu : u = 0
  · exact ⟨(0, 0), le_rfl, by simp [hu, wulffWalkVec]⟩
  · set z : ℂ := ⟨u.1, u.2⟩ with hzdef
    have hz : z ≠ 0 := fun h => hu (Prod.ext (by simpa [z] using congrArg Complex.re h)
      (by simpa [z] using congrArg Complex.im h))
    have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    refine ⟨(Complex.arg z, ‖z‖), norm_nonneg _, ?_⟩
    simp only [wulffWalkVec, wulffPolyDir]
    ext
    · show ‖z‖ * Real.cos (Complex.arg z) = u.1
      rw [Complex.cos_arg hz, mul_div_cancel₀ _ hn]
    · show ‖z‖ * Real.sin (Complex.arg z) = u.2
      rw [Complex.sin_arg, mul_div_cancel₀ _ hn]

theorem wlc_walk_of_path : ∀ (a : ℝ × ℝ) (vs : List (ℝ × ℝ)), ∃ L : List (ℝ × ℝ),
    (∀ e ∈ L, 0 ≤ e.2) ∧ wulffWalkVerts a L = a :: vs ∧
      L.map wulffWalkVec = (wulffPathChain (a :: vs)).map fun s => s.2 - s.1
  | a, [] => ⟨[], by simp, rfl, rfl⟩
  | a, b :: vs => by
    obtain ⟨L, hL, hv, hm⟩ := wlc_walk_of_path b vs
    obtain ⟨e, he, hev⟩ := wlc_polar (b - a)
    refine ⟨e :: L, ?_, ?_, ?_⟩
    · intro e' he'
      rcases List.mem_cons.1 he' with rfl | h
      · exact he
      · exact hL e' h
    · show a :: wulffWalkVerts (a + wulffWalkVec e) L = a :: b :: vs
      rw [hev, add_sub_cancel, hv]
    · rw [List.map_cons, hm, hev, wlc_path_cons2, List.map_cons]

theorem wlc_supp_nonneg (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2) (hY : wulffPolyYSum T = 0)
    (h0 : (0 : ℝ × ℝ) ∈ wulffPolyHalfPlanes w T) (u : ℝ × ℝ) :
    0 ≤ wulffSetSupportVec (wulffPolyHalfPlanes w T) u := by
  obtain ⟨e, he, hu⟩ := wlc_polar u
  rw [← hu, wulffWalkVec, wulffSetSupportVec_smul_dir _ _ _ he,
    ← wulff_support_fn_eq_sSup w T hA hy hY]
  apply mul_nonneg he
  have := (wulff_support_fn_isGreatest w T hA hy hY e.1).2 ⟨0, h0, rfl⟩
  simpa [wulffPolyCross] using this

theorem wlc_closed_wulff (v' w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2) (hY : wulffPolyYSum T = 0)
    (hW : 0 < wulffPolyShoelace v' (wulffPolyEdgesY T)) (a : ℝ × ℝ) (vs : List (ℝ × ℝ))
    (hcl : vs.getLastD a = a) :
    wulffChainShoelace (wulffPathChain (a :: vs)) * wulffPolyShoelace v' (wulffPolyEdgesY T) ≤
      wulffChainEnergy (wulffPolyHalfPlanes w T) (wulffPathChain (a :: vs)) ^ 2 := by
  obtain ⟨L, hL, hv, hm⟩ := wlc_walk_of_path a vs
  have hclosed : wulffWalkSum L = 0 := by
    have ht := wwn_telescope (G := ℝ × ℝ) (fun x => x) a vs
    show (L.map wulffWalkVec).sum = 0
    rw [hm]
    exact ht.trans (by rw [hcl, sub_self])
  have h := wulff_halfplane_walk_energy_sq a v' w T L hA hy hY hW hL hclosed
  have hS : wulffPolyShoelace a (wulffWalkEdges L) = wulffChainShoelace (wulffPathChain (a :: vs)) := by
    rw [wwn_walk_shoelace, hv]; rfl
  have hE : wulffWalkSetEnergy (wulffPolyHalfPlanes w T) L =
      wulffChainEnergy (wulffPolyHalfPlanes w T) (wulffPathChain (a :: vs)) := by
    unfold wulffWalkSetEnergy wulffChainEnergy
    have e1 : (L.map fun e => e.2 * wulffSetSupport (wulffPolyHalfPlanes w T) e.1) =
        (L.map wulffWalkVec).map (wulffSetSupportVec (wulffPolyHalfPlanes w T)) := by
      rw [List.map_map]
      refine List.map_congr_left fun e he => ?_
      simp only [Function.comp, wulffWalkVec]
      rw [wulffSetSupportVec_smul_dir _ _ _ (hL e he)]
    rw [e1, hm, List.map_map]
    rfl
  rw [hS, hE] at h
  exact h

theorem wlc_sum_sq {ι : Type*} (A : ℝ) (S E : ι → ℝ) : ∀ l : List ι,
    (∀ i ∈ l, 0 ≤ E i ∧ S i * A ≤ E i ^ 2) →
    0 ≤ (l.map E).sum ∧ (l.map S).sum * A ≤ (l.map E).sum ^ 2
  | [], _ => by simp
  | i :: l, h => by
    obtain ⟨h1, h2⟩ := h i List.mem_cons_self
    obtain ⟨h3, h4⟩ := wlc_sum_sq A S E l fun j hj => h j (List.mem_cons_of_mem _ hj)
    simp only [List.map_cons, List.sum_cons]
    constructor
    · linarith
    · nlinarith [mul_nonneg h1 h3]

theorem wlc_energy_nonneg (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2) (hY : wulffPolyYSum T = 0)
    (h0 : (0 : ℝ × ℝ) ∈ wulffPolyHalfPlanes w T) (Γ : List ((ℝ × ℝ) × (ℝ × ℝ))) :
    0 ≤ wulffChainEnergy (wulffPolyHalfPlanes w T) Γ := by
  unfold wulffChainEnergy
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
  exact wlc_supp_nonneg w T hA hy hY h0 _

theorem wlc_chain_wulff_pos (v' w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2) (hY : wulffPolyYSum T = 0)
    (hW : 0 < wulffPolyShoelace v' (wulffPolyEdgesY T))
    (h0 : (0 : ℝ × ℝ) ∈ wulffPolyHalfPlanes w T) (Γ : List ((ℝ × ℝ) × (ℝ × ℝ)))
    (hΓ : WulffChainBalanced Γ) :
    wulffChainShoelace Γ * wulffPolyShoelace v' (wulffPolyEdgesY T) ≤
      wulffChainEnergy (wulffPolyHalfPlanes w T) Γ ^ 2 := by
  obtain ⟨Cs, hcl, hperm⟩ := wulff_chain_euler_decomposition Γ hΓ
  have hE : wulffChainEnergy (wulffPolyHalfPlanes w T) Γ =
      (Cs.map fun C => wulffChainEnergy (wulffPolyHalfPlanes w T)
        (wulffPathChain (C.1 :: C.2))).sum :=
    wlc_sum_perm_flatMap _ Γ Cs hperm
  have hS : wulffChainShoelace Γ =
      (Cs.map fun C => wulffChainShoelace (wulffPathChain (C.1 :: C.2))).sum :=
    wlc_sum_perm_flatMap _ Γ Cs hperm
  rw [hE, hS]
  exact (wlc_sum_sq _ _ _ Cs fun C hC => ⟨wlc_energy_nonneg w T hA hy hY h0 _,
    wlc_closed_wulff v' w T hA hy hY hW C.1 C.2 (hcl C hC)⟩).2

/-! Reflection of the Wulff polygon through the origin. -/

theorem wlc_dir_pi (φ : ℝ) : wulffPolyDir (φ + π) = -wulffPolyDir φ := by
  simp [wulffPolyDir, Real.cos_add_pi, Real.sin_add_pi]

theorem wlc_gaps_shift (c : ℝ) : ∀ l : List ℝ, WulffPolyGaps (l.map (· + c)) ↔ WulffPolyGaps l
  | [] => by simp [WulffPolyGaps]
  | [a] => by simp [WulffPolyGaps]
  | a :: b :: l => by
    have ih := wlc_gaps_shift c (b :: l)
    simp only [List.map_cons] at ih ⊢
    simp only [WulffPolyGaps, ih]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩

theorem wlc_last_shift (c : ℝ) : ∀ (a : ℝ) (l : List ℝ),
    wulffPolyLast (a + c) (l.map (· + c)) = wulffPolyLast a l + c
  | a, [] => rfl
  | a, b :: l => by
    simp only [List.map_cons, wulffPolyLast]
    exact wlc_last_shift c b l

theorem wlc_angles_shift (c : ℝ) (l : List ℝ) (h : WulffPolyAngles l) :
    WulffPolyAngles (l.map (· + c)) := by
  cases l with
  | nil => exact h.elim
  | cons a l =>
    obtain ⟨hg, h1, h2⟩ := h
    simp only [List.map_cons, WulffPolyAngles]
    refine ⟨(wlc_gaps_shift c (a :: l)).2 hg, ?_, ?_⟩ <;> rw [wlc_last_shift] <;> linarith

theorem wlc_ysum_pi : ∀ T : List (ℝ × ℝ × ℝ),
    wulffPolyYSum (T.map fun t => (t.1 + π, t.2.1, t.2.2)) = -wulffPolyYSum T
  | [] => by simp [wulffPolyYSum]
  | t :: T => by
    have ih := wlc_ysum_pi T
    simp only [wulffPolyYSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, wlc_dir_pi, smul_neg, neg_add]

theorem wlc_edges_pi (T : List (ℝ × ℝ × ℝ)) :
    wulffPolyEdgesY (T.map fun t => (t.1 + π, t.2.1, t.2.2)) =
      (wulffPolyEdgesY T).map Neg.neg := by
  simp [wulffPolyEdgesY, List.map_map, Function.comp_def, wlc_dir_pi]

theorem wlc_shoelace_neg : ∀ (v : ℝ × ℝ) (E : List (ℝ × ℝ)),
    wulffPolyShoelace (-v) (E.map Neg.neg) = wulffPolyShoelace v E
  | v, [] => rfl
  | v, e :: E => by
    simp only [List.map_cons, wulffPolyShoelace]
    rw [← neg_add, wlc_shoelace_neg (v + e) E]
    simp only [wulffPolyCross, Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add]
    ring

theorem wlc_halfplanes_pi (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (p : ℝ × ℝ) :
    p ∈ wulffPolyHalfPlanes (-w) (T.map fun t => (t.1 + π, t.2.1, t.2.2)) ↔
      -p ∈ wulffPolyHalfPlanes w T := by
  simp only [wulffPolyHalfPlanes, Set.mem_ofPred_eq]
  constructor
  · intro h P Q t hT
    have := h (P.map fun t => (t.1 + π, t.2.1, t.2.2)) (Q.map fun t => (t.1 + π, t.2.1, t.2.2))
      (t.1 + π, t.2.1, t.2.2) (by rw [hT, List.map_append, List.map_cons])
    rw [wlc_ysum_pi, wlc_dir_pi] at this
    simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] at this ⊢
    linarith
  · intro h P Q t hT
    obtain ⟨P0, R0, hT0, hP0, hR0⟩ := List.map_eq_append_iff.1 hT
    obtain ⟨t0, Q0, hR0', ht0, -⟩ := List.map_eq_cons_iff.1 hR0
    subst hP0 ht0
    have := h P0 Q0 t0 (by rw [hT0, hR0'])
    rw [wlc_ysum_pi, wlc_dir_pi]
    simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] at this ⊢
    linarith

theorem wlc_supp_pi (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (u : ℝ × ℝ) :
    wulffSetSupportVec (wulffPolyHalfPlanes (-w) (T.map fun t => (t.1 + π, t.2.1, t.2.2))) (-u) =
      wulffSetSupportVec (wulffPolyHalfPlanes w T) u := by
  unfold wulffSetSupportVec
  congr 1
  ext x
  simp only [Set.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨-p, (wlc_halfplanes_pi w T p).1 hp, by
      simp only [wulffPolyCross, Prod.fst_neg, Prod.snd_neg]; ring⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨-q, (wlc_halfplanes_pi w T (-q)).2 (by simpa using hq), by
      simp only [wulffPolyCross, Prod.fst_neg, Prod.snd_neg]; ring⟩

theorem wlc_shoelace_swap : ∀ Γ : List ((ℝ × ℝ) × (ℝ × ℝ)),
    wulffChainShoelace (Γ.map Prod.swap) = -wulffChainShoelace Γ
  | [] => by simp [wulffChainShoelace]
  | s :: Γ => by
    have ih := wlc_shoelace_swap Γ
    simp only [wulffChainShoelace, List.map_cons, List.sum_cons, Prod.fst_swap,
      Prod.snd_swap] at ih ⊢
    rw [ih]; simp only [wulffPolyCross]; ring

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
  have hpos := wlc_chain_wulff_pos v' w T hA hy hY hW h0 Γ hΓ
  have hE0 := wlc_energy_nonneg w T hA hy hY h0 Γ
  have hA' : WulffPolyAngles ((T.map fun t => (t.1 + π, t.2.1, t.2.2)).map Prod.fst) := by
    have e : ((T.map fun t => (t.1 + π, t.2.1, t.2.2)).map Prod.fst) =
        (T.map Prod.fst).map (· + π) := by
      simp [List.map_map, Function.comp_def]
    rw [e]
    exact wlc_angles_shift π _ hA
  have hy' : ∀ t ∈ T.map fun t => (t.1 + π, t.2.1, t.2.2), 0 ≤ t.2.2 := by
    intro t ht
    obtain ⟨t0, ht0, rfl⟩ := List.mem_map.1 ht
    exact hy t0 ht0
  have hY' : wulffPolyYSum (T.map fun t => (t.1 + π, t.2.1, t.2.2)) = 0 := by
    rw [wlc_ysum_pi, hY, neg_zero]
  have hW' : 0 < wulffPolyShoelace (-v')
      (wulffPolyEdgesY (T.map fun t => (t.1 + π, t.2.1, t.2.2))) := by
    rw [wlc_edges_pi, wlc_shoelace_neg]; exact hW
  have h0' : (0 : ℝ × ℝ) ∈ wulffPolyHalfPlanes (-w) (T.map fun t => (t.1 + π, t.2.1, t.2.2)) :=
    (wlc_halfplanes_pi w T 0).2 (by simpa using h0)
  have hΓ' : WulffChainBalanced (Γ.map Prod.swap) := by
    unfold WulffChainBalanced at hΓ ⊢
    simp only [List.map_map, Function.comp_def, Prod.fst_swap, Prod.snd_swap]
    exact hΓ.symm
  have hneg := wlc_chain_wulff_pos (-v') (-w) _ hA' hy' hY' hW' h0' _ hΓ'
  have hS' : wulffChainShoelace (Γ.map Prod.swap) = -wulffChainShoelace Γ :=
    wlc_shoelace_swap Γ
  have hE' : wulffChainEnergy (wulffPolyHalfPlanes (-w) (T.map fun t => (t.1 + π, t.2.1, t.2.2)))
      (Γ.map Prod.swap) = wulffChainEnergy (wulffPolyHalfPlanes w T) Γ := by
    unfold wulffChainEnergy
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun s _ => ?_
    simp only [Function.comp, Prod.fst_swap, Prod.snd_swap]
    rw [← neg_sub, wlc_supp_pi]
  rw [hS', hE', wlc_edges_pi, wlc_shoelace_neg] at hneg
  refine ⟨hE0, ?_⟩
  rcases abs_cases (wulffChainShoelace Γ) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

/-! ### Closed facet walks against their convex rearrangement -/

theorem wlc_verts_length : ∀ (v : ℝ × ℝ) (L : List (ℝ × ℝ)),
    (wulffWalkVerts v L).length = L.length + 1
  | v, [] => rfl
  | v, e :: L => by
    simp only [wulffWalkVerts, List.length_cons, wlc_verts_length _ L]

theorem wlc_walk_chain_energy (W : Set (ℝ × ℝ)) : ∀ (v : ℝ × ℝ) (L : List (ℝ × ℝ)),
    (∀ e ∈ L, 0 ≤ e.2) →
    wulffChainEnergy W (wulffPathChain (wulffWalkVerts v L)) = wulffWalkSetEnergy W L
  | v, [], _ => by simp [wulffChainEnergy, wulffPathChain, wulffWalkVerts, wulffWalkSetEnergy]
  | v, e :: L, h => by
    have ih := wlc_walk_chain_energy W (v + wulffWalkVec e) L fun e' he' =>
      h e' (List.mem_cons_of_mem _ he')
    rw [wwn_walk_verts_cons] at ih
    rw [show wulffWalkVerts v (e :: L) = v :: wulffWalkVerts (v + wulffWalkVec e) L from rfl,
      wwn_walk_verts_cons (v + wulffWalkVec e) L, wlc_path_cons2]
    simp only [wulffChainEnergy, wulffWalkSetEnergy, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, add_sub_cancel_left, wulffWalkVec,
      wulffSetSupportVec_smul_dir _ _ _ (h e List.mem_cons_self)]

theorem wlc_mem_verts (w : ℝ × ℝ) (U : List (ℝ × ℝ × ℝ)) : w ∈ wulffPolyVerts w U := by
  cases U <;> simp [wulffPolyVerts]

/-- Set-up for a closed facet walk `L` with lengths `x`: the convex rearrangement `W = R(L)`, placed
with first vertex `0` (the facet list `(φᵢ, xᵢ, xᵢ)`), is admissible, contains the origin, has
`2|W| = Q(x)`, and the energy of the chain of `L` against `W` is `Q(x)`. -/
theorem wlc_facet_setup (v v' : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0) :
    WulffPolyAngles ((wulffPolyDiagX T).map Prod.fst) ∧ (∀ t ∈ wulffPolyDiagX T, 0 ≤ t.2.2) ∧
      wulffPolyYSum (wulffPolyDiagX T) = 0 ∧
      wulffPolyShoelace v' (wulffPolyEdgesY (wulffPolyDiagX T)) = wulffPolyMixed (wulffPolyDiagX T) ∧
      (0 : ℝ × ℝ) ∈ wulffPolyHalfPlanes 0 (wulffPolyDiagX T) ∧
      wulffChainEnergy (wulffPolyHalfPlanes 0 (wulffPolyDiagX T))
        (wulffPathChain (wulffWalkVerts v L)) = wulffPolyMixed (wulffPolyDiagX T) := by
  have hX : wulffPolyXSum T = 0 := (wulff_walk_area_le v v T L hA hL hdir hlen hclosed).1
  have hA' : WulffPolyAngles ((wulffPolyDiagX T).map Prod.fst) := by
    have e : (wulffPolyDiagX T).map Prod.fst = T.map Prod.fst := by
      simp [wulffPolyDiagX, List.map_map, Function.comp_def]
    rw [e]; exact hA
  have hy' : ∀ t ∈ wulffPolyDiagX T, 0 ≤ t.2.2 := by
    intro t ht
    obtain ⟨t0, ht0, rfl⟩ := List.mem_map.1 ht
    show 0 ≤ t0.2.1
    rw [← hlen t0 ht0]
    unfold wulffWalkLength
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    split_ifs
    · exact hL e he
    · exact le_rfl
  have hY' : wulffPolyYSum (wulffPolyDiagX T) = 0 := by
    rw [← hX]; simp [wulffPolyYSum, wulffPolyXSum, wulffPolyDiagX, List.map_map, Function.comp_def]
  have hX' : wulffPolyXSum (wulffPolyDiagX T) = 0 := by
    rw [← hX]; simp [wulffPolyXSum, wulffPolyDiagX, List.map_map, Function.comp_def]
  have hdir' : ∀ e ∈ L, ∃ t ∈ wulffPolyDiagX T, wulffPolyDir e.1 = wulffPolyDir t.1 := by
    intro e he
    obtain ⟨t, ht, hdt⟩ := hdir e he
    exact ⟨(t.1, t.2.1, t.2.1), List.mem_map_of_mem ht, hdt⟩
  refine ⟨hA', hy', hY', ?_, ?_, ?_⟩
  · have e : wulffPolyEdgesY (wulffPolyDiagX T) = wulffPolyEdgesX T := by
      simp [wulffPolyEdgesY, wulffPolyEdgesX, wulffPolyDiagX, List.map_map, Function.comp_def]
    rw [e]; exact wulffPolyShoelace_eq_mixed v' T hX
  · rw [wulff_halfplanes_eq_convexHull 0 _ hA' hy' hY']
    exact subset_convexHull ℝ _ (wlc_mem_verts 0 _)
  · rw [wlc_walk_chain_energy _ v L hL, wulff_walk_set_energy_eq 0 _ hA' hy' hY' L,
      wulff_walk_cryst_energy_facet 0 _ hA' hy' hY' L hdir']
    have e3 : wulffWalkEnergy 0 (wulffPolyDiagX T) L = wulffPolyEnergy 0 (wulffPolyDiagX T) := by
      unfold wulffWalkEnergy wulffPolyEnergy
      congr 2
      simp only [wulffPolyDiagX, List.map_map, Function.comp_def]
      exact List.map_congr_left fun t ht => hlen t ht
    rw [e3, wulffPolyEnergy_eq_mixed 0 _ hX' hY']

theorem wlc_range_flatMap (f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (G : ℕ → List ((ℝ × ℝ) × (ℝ × ℝ))) :
    ∀ N : ℕ, (((List.range N).flatMap G).map f).sum = ∑ j ∈ Finset.range N, ((G j).map f).sum
  | 0 => by simp
  | N + 1 => by
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append,
      wlc_range_flatMap f G N, Finset.sum_range_succ]
    simp

theorem wlc_subperm_sum_le {α : Type*} (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) {l₁ l₂ : List α}
    (h : l₁.Subperm l₂) : (l₁.map f).sum ≤ (l₂.map f).sum := by
  obtain ⟨l, hl, hsub⟩ := h
  rw [← (hl.map f).sum_eq]
  exact (hsub.map f).sum_le_sum fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact hf y

/-! ### The winding inequality from level chains (`wulff_walk_winding_sq_le_of_level_chains`) -/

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
  obtain ⟨hA', hy', hY', hArea, h0, hEQ⟩ := wlc_facet_setup v 0 T L hA hL hdir hlen hclosed
  obtain ⟨rest, hr, hl⟩ := wwn_walk_closed v L hclosed
  have hlen' : rest.length = L.length := by
    have h := wlc_verts_length v L
    rw [hr, List.length_cons] at h
    omega
  set Q := wulffPolyMixed (wulffPolyDiagX T) with hQdef
  set W := wulffPolyHalfPlanes 0 (wulffPolyDiagX T) with hWdef
  have hEnn : ∀ s : (ℝ × ℝ) × (ℝ × ℝ), 0 ≤ wulffSetSupportVec W (s.2 - s.1) := fun s =>
    wlc_supp_nonneg 0 _ hA' hy' hY' h0 _
  -- total energy of the level chains
  have hsum : (∑ j ∈ Finset.range rest.length,
      (wulffChainEnergy W (ΓP j) + wulffChainEnergy W (ΓN j))) ≤ Q := by
    have h1 : ((((List.range L.length).flatMap fun j => ΓP j ++ ΓN j)).map
        fun s => wulffSetSupportVec W (s.2 - s.1)).sum ≤
        ((wulffChainSplit (wulffPathChain (wulffWalkVerts v L)) tss).map
          fun s => wulffSetSupportVec W (s.2 - s.1)).sum :=
      wlc_subperm_sum_le (α := (ℝ × ℝ) × (ℝ × ℝ)) _ hEnn hsub
    rw [wlc_range_flatMap] at h1
    have h2 := (wulff_chain_split_eq W (wulffPathChain (wulffWalkVerts v L)) tss htss).2.2
    unfold wulffChainEnergy at h2 hEQ
    rw [h2, hEQ] at h1
    rw [hlen']
    refine le_trans (le_of_eq ?_) h1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [wulffChainEnergy, List.map_append, List.sum_append]
  rw [hr] at hlev ⊢
  obtain ⟨hsets, -, -⟩ := wulff_winding_level_sets v rest hl
  refine wulff_winding_sq_le_of_level_energies v rest hl Q hQ
    (fun j => wulffChainEnergy W (ΓP j)) (fun j => wulffChainEnergy W (ΓN j)) (fun j hj => ?_) hsum
  rw [hlen'] at hj
  obtain ⟨hbP, hbN⟩ := hbal j hj
  obtain ⟨hlP, hlN⟩ := hlev j hj
  obtain ⟨hmP, hmN, -, -⟩ := hsets ((j : ℤ) + 1) (by omega)
  obtain ⟨hEP, hWP⟩ := wulff_chain_energy_sq 0 0 _ hA' hy' hY' (by rw [hArea]; exact hQ) h0 _ hbP
  obtain ⟨hEN, hWN⟩ := wulff_chain_energy_sq 0 0 _ hA' hy' hY' (by rw [hArea]; exact hQ) h0 _ hbN
  rw [hArea] at hWP hWN
  obtain ⟨-, hIP⟩ := wulff_chain_winding_integral _ hbP
  obtain ⟨-, hIN⟩ := wulff_chain_winding_integral _ hbN
  have hvP : ∫ p, (wulffChainWinding (ΓP j) p : ℝ) =
      (volume {p | (j : ℤ) + 1 ≤ wulffWinding (v :: rest) p}).toReal := by
    rw [← measureReal_def, ← integral_indicator_one hmP]
    refine integral_congr_ae ?_
    filter_upwards [hlP] with p hp
    rw [hp]
    by_cases hc : (j : ℤ) + 1 ≤ wulffWinding (v :: rest) p
    · rw [ite_eq_left hc, Set.indicator_of_mem
        (show p ∈ {p | (j : ℤ) + 1 ≤ wulffWinding (v :: rest) p} from hc)]
      simp
    · rw [ite_eq_right hc, Set.indicator_of_notMem
        (show p ∉ {p | (j : ℤ) + 1 ≤ wulffWinding (v :: rest) p} from hc)]
      simp
  have hvN : ∫ p, (wulffChainWinding (ΓN j) p : ℝ) =
      -(volume {p | wulffWinding (v :: rest) p ≤ -((j : ℤ) + 1)}).toReal := by
    rw [← measureReal_def, ← integral_indicator_one hmN, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hlN] with p hp
    rw [hp]
    by_cases hc : wulffWinding (v :: rest) p ≤ -((j : ℤ) + 1)
    · rw [ite_eq_left hc, Set.indicator_of_mem
        (show p ∈ {p | wulffWinding (v :: rest) p ≤ -((j : ℤ) + 1)} from hc)]
      simp
    · rw [ite_eq_right hc, Set.indicator_of_notMem
        (show p ∉ {p | wulffWinding (v :: rest) p ≤ -((j : ℤ) + 1)} from hc)]
      simp
  have hSP : wulffChainShoelace (ΓP j) =
      2 * (volume {p | (j : ℤ) + 1 ≤ wulffWinding (v :: rest) p}).toReal := by
    rw [← hIP, hvP]
  have hSN : wulffChainShoelace (ΓN j) =
      -(2 * (volume {p | wulffWinding (v :: rest) p ≤ -((j : ℤ) + 1)}).toReal) := by
    rw [← hIN, hvN]; ring
  have hpos1 : 0 ≤ (volume {p | (j : ℤ) + 1 ≤ wulffWinding (v :: rest) p}).toReal :=
    ENNReal.toReal_nonneg
  have hpos2 : 0 ≤ (volume {p | wulffWinding (v :: rest) p ≤ -((j : ℤ) + 1)}).toReal :=
    ENNReal.toReal_nonneg
  rw [hSP, abs_of_nonneg (by linarith)] at hWP
  rw [hSN, abs_neg, abs_of_nonneg (by linarith)] at hWN
  refine ⟨hEP, hEN, ?_, ?_⟩
  · nlinarith
  · nlinarith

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
  have h1 := wulff_walk_winding_sq_le_of_level_chains v T L hA hL hdir hlen hclosed hQ tss htss
    ΓP ΓN hbal hlev hsub
  have h2 := (wulff_walk_hull_floor_of_winding v L hclosed).2
  linarith

/-! ### The jump of the winding number across a piece of the path (`wulff_winding_jump`) -/

theorem wlc_eventually_list {β : Type*} {F : Filter ℝ} (P : β → ℝ → Prop) :
    ∀ l : List β, (∀ e ∈ l, ∀ᶠ δ in F, P e δ) → ∀ᶠ δ in F, ∀ e ∈ l, P e δ
  | [], _ => Eventually.of_forall fun _ e he => by simp at he
  | e :: l, h => by
    filter_upwards [h e List.mem_cons_self,
      wlc_eventually_list P l fun e' he' => h e' (List.mem_cons_of_mem _ he')] with δ h1 h2
    intro e' he'
    rcases List.mem_cons.1 he' with rfl | he'
    · exact h1
    · exact h2 e' he'

theorem wlc_cross_swap (c d p : ℝ × ℝ) : wulffEdgeCrossing d c p = -wulffEdgeCrossing c d p := by
  unfold wulffEdgeCrossing
  by_cases h : c.1 = d.1
  · simp [h]
  · have hh : wulffEdgeHeight d c p.1 = wulffEdgeHeight c d p.1 := by
      unfold wulffEdgeHeight
      have h1 : d.1 - c.1 ≠ 0 := sub_ne_zero.2 (Ne.symm h)
      have h2 : c.1 - d.1 ≠ 0 := sub_ne_zero.2 h
      field_simp
      ring
    rw [hh]; ring

theorem wlc_tendsto_add (m n : ℝ × ℝ) : Tendsto (fun δ : ℝ => m + δ • n) (𝓝[>] 0) (𝓝 m) := by
  have h : Continuous fun δ : ℝ => m + δ • n :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h' := h.tendsto 0
  simp only [zero_smul, add_zero] at h'
  exact h'.mono_left nhdsWithin_le_nhds

theorem wlc_tendsto_sub (m n : ℝ × ℝ) : Tendsto (fun δ : ℝ => m - δ • n) (𝓝[>] 0) (𝓝 m) := by
  have h : Continuous fun δ : ℝ => m - δ • n :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have h' := h.tendsto 0
  simp only [zero_smul, sub_zero] at h'
  exact h'.mono_left nhdsWithin_le_nhds

/-- Across a point `m` not on the segment `a → b`, the crossing count of the segment changes only
through the brackets of its end points on the vertical line through `m`. -/
theorem wlc_noncopy_jump (a b m n : ℝ × ℝ) (hm : m ∉ segment ℝ a b) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      wulffEdgeCrossing a b (m + δ • n) - wulffEdgeCrossing a b (m - δ • n) =
        (if 0 < n.1 then 1 else if n.1 < 0 then -1 else 0) *
          ((if b.1 = m.1 ∧ m.2 < b.2 then 1 else 0) - (if a.1 = m.1 ∧ m.2 < a.2 then 1 else 0)) := by
  have hj := wwn_crossing_jump a b m hm
  have h := wwn_crossing_eventually a b m hm
  filter_upwards [(wlc_tendsto_add m n).eventually h, (wlc_tendsto_sub m n).eventually h,
    eventually_mem_nhdsWithin] with δ h1 h2 hδ
  rw [h1, h2]
  have hδ' : (0 : ℝ) < δ := hδ
  simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
  rcases lt_trichotomy n.1 0 with hn | hn | hn
  · have e1 : ¬ m.1 ≤ m.1 + δ * n.1 := by nlinarith
    have e2 : m.1 ≤ m.1 - δ * n.1 := by nlinarith
    rw [ite_eq_right e1, ite_eq_left e2, ite_eq_right (not_lt.2 hn.le), ite_eq_left hn, ← hj]
    ring
  · simp [hn]
  · have e1 : m.1 ≤ m.1 + δ * n.1 := by nlinarith
    have e2 : ¬ m.1 ≤ m.1 - δ * n.1 := by nlinarith
    rw [ite_eq_left e1, ite_eq_right e2, ite_eq_left hn, ← hj]
    ring

/-- Across an interior point `m` of the segment `c → d` itself, in the direction of its left
normal `n`, the crossing count changes by `1` plus the bracket correction. -/
theorem wlc_copy_jump (c d m n : ℝ × ℝ) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hcd : c ≠ d)
    (hm : m = c + θ • (d - c)) (hn : n = (c.2 - d.2, d.1 - c.1)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      wulffEdgeCrossing c d (m + δ • n) - wulffEdgeCrossing c d (m - δ • n) =
        (if 0 < n.1 then 1 else if n.1 < 0 then -1 else 0) *
          ((if d.1 = m.1 ∧ m.2 < d.2 then 1 else 0) -
            (if c.1 = m.1 ∧ m.2 < c.2 then 1 else 0)) + 1 := by
  have hm1 : m.1 = c.1 + θ * (d.1 - c.1) := by rw [hm]; simp
  have hm2 : m.2 = c.2 + θ * (d.2 - c.2) := by rw [hm]; simp
  have hn1 : n.1 = c.2 - d.2 := by rw [hn]
  have hn2 : n.2 = d.1 - c.1 := by rw [hn]
  by_cases hv : c.1 = d.1
  · have hz : ∀ p, wulffEdgeCrossing c d p = 0 := fun p => by unfold wulffEdgeCrossing; simp [hv]
    have h2 : c.2 ≠ d.2 := fun h => hcd (Prod.ext hv h)
    refine Eventually.of_forall fun δ => ?_
    rw [hz, hz]
    have hmd1 : d.1 = m.1 := by rw [hm1, hv]; ring
    have hmc1 : c.1 = m.1 := by rw [hm1, hv]; ring
    rcases lt_or_gt_of_ne h2 with h | h
    · have s1 : ¬ 0 < n.1 := by rw [hn1]; linarith
      have s2 : n.1 < 0 := by rw [hn1]; linarith
      have g1 : d.1 = m.1 ∧ m.2 < d.2 := ⟨hmd1, by rw [hm2]; nlinarith⟩
      have g2 : ¬ (c.1 = m.1 ∧ m.2 < c.2) := fun h' => by
        have := h'.2; rw [hm2] at this; nlinarith
      rw [ite_eq_right s1, ite_eq_left s2, ite_eq_left g1, ite_eq_right g2]
      norm_num
    · have s1 : 0 < n.1 := by rw [hn1]; linarith
      have g1 : ¬ (d.1 = m.1 ∧ m.2 < d.2) := fun h' => by
        have := h'.2; rw [hm2] at this; nlinarith
      have g2 : c.1 = m.1 ∧ m.2 < c.2 := ⟨hmc1, by rw [hm2]; nlinarith⟩
      rw [ite_eq_left s1, ite_eq_right g1, ite_eq_left g2]
      norm_num
  · have hD : d.1 - c.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hv)
    have g1 : ¬ (d.1 = m.1 ∧ m.2 < d.2) := fun h' => by
      have h3 := h'.1
      rw [hm1] at h3
      have h4 : (1 - θ) * (d.1 - c.1) = 0 := by linarith
      rcases mul_eq_zero.1 h4 with h | h
      · linarith
      · exact hD h
    have g2 : ¬ (c.1 = m.1 ∧ m.2 < c.2) := fun h' => by
      have h3 := h'.1
      rw [hm1] at h3
      have h4 : θ * (d.1 - c.1) = 0 := by linarith
      rcases mul_eq_zero.1 h4 with h | h
      · linarith
      · exact hD h
    rw [ite_eq_right g1, ite_eq_right g2, sub_self, mul_zero, zero_add]
    have hlo : min c.1 d.1 < m.1 := by
      rw [hm1]
      rcases lt_or_gt_of_ne hv with h | h
      · rw [min_eq_left h.le]; nlinarith
      · rw [min_eq_right h.le]; nlinarith
    have hhi : m.1 < max c.1 d.1 := by
      rw [hm1]
      rcases lt_or_gt_of_ne hv with h | h
      · rw [max_eq_right h.le]; nlinarith
      · rw [max_eq_left h.le]; nlinarith
    have hev : ∀ᶠ q in 𝓝 m, q.1 ∈ Ioo (min c.1 d.1) (max c.1 d.1) :=
      (continuous_fst.tendsto m).eventually (Ioo_mem_nhds hlo hhi)
    filter_upwards [(wlc_tendsto_add m n).eventually hev, (wlc_tendsto_sub m n).eventually hev,
      eventually_mem_nhdsWithin] with δ hx hx' hδ
    have hδ' : (0 : ℝ) < δ := hδ
    obtain ⟨p, hp⟩ : ∃ p : ℝ × ℝ, p = m + δ • n := ⟨_, rfl⟩
    obtain ⟨p', hp'⟩ : ∃ p' : ℝ × ℝ, p' = m - δ • n := ⟨_, rfl⟩
    rw [← hp] at hx ⊢
    rw [← hp'] at hx' ⊢
    have hp1 : p.1 = c.1 + θ * (d.1 - c.1) + δ * (c.2 - d.2) := by
      rw [hp, ← hm1, ← hn1]; simp
    have hp2 : p.2 = c.2 + θ * (d.2 - c.2) + δ * (d.1 - c.1) := by
      rw [hp, ← hm2, ← hn2]; simp
    have hq1 : p'.1 = c.1 + θ * (d.1 - c.1) - δ * (c.2 - d.2) := by
      rw [hp', ← hm1, ← hn1]; simp
    have hq2 : p'.2 = c.2 + θ * (d.2 - c.2) - δ * (d.1 - c.1) := by
      rw [hp', ← hm2, ← hn2]; simp
    have k1 : p.2 - wulffEdgeHeight c d p.1 =
        δ * ((d.1 - c.1) ^ 2 + (d.2 - c.2) ^ 2) / (d.1 - c.1) := by
      unfold wulffEdgeHeight; rw [hp1, hp2]; field_simp; ring
    have k2 : p'.2 - wulffEdgeHeight c d p'.1 =
        -(δ * ((d.1 - c.1) ^ 2 + (d.2 - c.2) ^ 2) / (d.1 - c.1)) := by
      unfold wulffEdgeHeight; rw [hq1, hq2]; field_simp; ring
    have hs : 0 < (d.1 - c.1) ^ 2 + (d.2 - c.2) ^ 2 := by
      have := mul_self_pos.2 hD
      nlinarith [sq_nonneg (d.2 - c.2)]
    unfold wulffEdgeCrossing
    rcases lt_or_gt_of_ne hv with h | h
    · rw [min_eq_left h.le, max_eq_right h.le] at hx hx'
      have hpos : 0 < δ * ((d.1 - c.1) ^ 2 + (d.2 - c.2) ^ 2) / (d.1 - c.1) :=
        div_pos (mul_pos hδ' hs) (sub_pos.2 h)
      have u1 : ¬ p.2 < wulffEdgeHeight c d p.1 := by intro h'; linarith
      have u2 : p'.2 < wulffEdgeHeight c d p'.1 := by linarith
      rw [ite_eq_right (not_le.2 hx.2), ite_eq_left hx.1.le, ite_eq_right u1,
        ite_eq_right (not_le.2 hx'.2), ite_eq_left hx'.1.le, ite_eq_left u2]
      norm_num
    · rw [min_eq_right h.le, max_eq_left h.le] at hx hx'
      have hneg : δ * ((d.1 - c.1) ^ 2 + (d.2 - c.2) ^ 2) / (d.1 - c.1) < 0 :=
        div_neg_of_pos_of_neg (mul_pos hδ' hs) (sub_neg.2 h)
      have u1 : p.2 < wulffEdgeHeight c d p.1 := by linarith
      have u2 : ¬ p'.2 < wulffEdgeHeight c d p'.1 := by intro h'; linarith
      rw [ite_eq_left hx.1.le, ite_eq_right (not_le.2 hx.2), ite_eq_left u1,
        ite_eq_left hx'.1.le, ite_eq_right (not_le.2 hx'.2), ite_eq_right u2]
      norm_num

theorem wlc_kappa_sum (c d : ℝ × ℝ) (hcd : c ≠ d) : ∀ l : List ((ℝ × ℝ) × (ℝ × ℝ)),
    (l.map fun e => if e = (c, d) then (1 : ℤ) else if e = (d, c) then -1 else 0).sum =
      (l.count (c, d) : ℤ) - (l.count (d, c) : ℤ)
  | [] => by simp
  | e :: l => by
    rw [List.map_cons, List.sum_cons, wlc_kappa_sum c d hcd l, List.count_cons, List.count_cons]
    have hdc : (d, c) ≠ (c, d) := fun h => hcd (Prod.mk.inj h).2
    by_cases h1 : e = (c, d)
    · subst h1; simp [hdc.symm]; omega
    · by_cases h2 : e = (d, c)
      · subst h2; simp [hdc]; omega
      · simp [h1, h2]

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
  have hmseg : m ∈ segment ℝ c d := openSegment_subset_segment ℝ c d hm
  rw [openSegment_eq_image'] at hm
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hmθ⟩ := hm
  have hdc : (d, c) ≠ (c, d) := fun h => hcd (Prod.mk.inj h).2
  have hev : ∀ e ∈ wulffPathChain (a :: vs), ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      wulffEdgeCrossing e.1 e.2 (m + δ • (c.2 - d.2, d.1 - c.1)) -
          wulffEdgeCrossing e.1 e.2 (m - δ • (c.2 - d.2, d.1 - c.1)) =
        (if 0 < (c.2 - d.2, d.1 - c.1).1 then 1 else if (c.2 - d.2, d.1 - c.1).1 < 0 then -1
          else 0) *
          ((if e.2.1 = m.1 ∧ m.2 < e.2.2 then 1 else 0) -
            (if e.1.1 = m.1 ∧ m.2 < e.1.2 then 1 else 0)) +
        (if e = (c, d) then 1 else if e = (d, c) then -1 else 0) := by
    intro e he
    by_cases hme : m ∈ segment ℝ e.1 e.2
    · rcases hon e he hme with rfl | rfl
      · filter_upwards [wlc_copy_jump c d m _ θ hθ0 hθ1 hcd hmθ.symm rfl] with δ hδ
        rw [hδ, ite_eq_left rfl]
      · filter_upwards [wlc_copy_jump c d m _ θ hθ0 hθ1 hcd hmθ.symm rfl] with δ hδ
        rw [wlc_cross_swap c d, wlc_cross_swap c d, ite_eq_right hdc, ite_eq_left rfl]
        linarith
    · have h1 : e ≠ (c, d) := fun h => hme (by rw [h]; exact hmseg)
      have h2 : e ≠ (d, c) := fun h => hme (by rw [h, segment_symm]; exact hmseg)
      filter_upwards [wlc_noncopy_jump e.1 e.2 m (c.2 - d.2, d.1 - c.1) hme] with δ hδ
      rw [hδ, ite_eq_right h1, ite_eq_right h2, add_zero]
  filter_upwards [wlc_eventually_list _ _ hev] with δ hδ
  show ((wulffPathChain (a :: vs)).map
      fun e => wulffEdgeCrossing e.1 e.2 (m + δ • (c.2 - d.2, d.1 - c.1))).sum -
    ((wulffPathChain (a :: vs)).map
      fun e => wulffEdgeCrossing e.1 e.2 (m - δ • (c.2 - d.2, d.1 - c.1))).sum = _
  rw [← wwn_sum_map_sub, List.map_congr_left hδ, List.sum_map_add, List.sum_map_mul_left]
  have ht : ((wulffPathChain (a :: vs)).map fun e : (ℝ × ℝ) × (ℝ × ℝ) =>
      (if e.2.1 = m.1 ∧ m.2 < e.2.2 then (1 : ℤ) else 0) -
        (if e.1.1 = m.1 ∧ m.2 < e.1.2 then 1 else 0)).sum = 0 := by
    have := wwn_telescope (G := ℤ) (fun v => if v.1 = m.1 ∧ m.2 < v.2 then 1 else 0) a vs
    rw [hcl, sub_self] at this
    exact this
  rw [ht, mul_zero, zero_add]
  exact wlc_kappa_sum c d hcd _

end Coelestis.Surface
