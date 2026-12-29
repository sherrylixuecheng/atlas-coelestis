import Coelestis.Surface.WulffLevelChains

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

/-! ### A one-dimensional threshold identity -/

theorem wls_sum_congr {ι : Type*} (l : List ι) (f g : ι → ℤ) (h : ∀ i ∈ l, f i = g i) :
    (l.map f).sum = (l.map g).sum := by
  rw [List.map_congr_left h]

theorem wls_sum_add {ι : Type*} (l : List ι) (f g : ι → ℤ) :
    (l.map fun i => f i + g i).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem wls_sum_zero {ι : Type*} (l : List ι) (f : ι → ℤ) (h : ∀ i ∈ l, f i = 0) :
    (l.map f).sum = 0 := by
  rw [wls_sum_congr l f (fun _ => 0) h]; simp

/-- Threshold identity, strict form: if each group of equal heights `g = γ` of the labelled list
`D` contributes the change of `[ℓ ≤ ·]` between the values `∑_{γ ≤ g} σ` and `∑_{γ < g} σ` of `I`,
then the part of `D` strictly above any `γ` contributes `[ℓ ≤ ∑_{γ < g} σ] − [ℓ ≤ 0]`. -/
theorem wls_threshold_strict {ι : Type*} (I D : List ι) (σ : ι → ℤ) (g : ι → ℝ) (ℓ : ℤ)
    (hD : ∀ i ∈ D, σ i ≠ 0 → i ∈ I)
    (hgroup : ∀ γ : ℝ, (D.map fun i => if g i = γ then σ i else 0).sum =
        (if ℓ ≤ (I.map fun i => if γ ≤ g i then σ i else 0).sum then 1 else 0) -
        (if ℓ ≤ (I.map fun i => if γ < g i then σ i else 0).sum then 1 else 0)) (γ : ℝ) :
    (D.map fun i => if γ < g i then σ i else 0).sum =
        (if ℓ ≤ (I.map fun i => if γ < g i then σ i else 0).sum then 1 else 0) -
        (if ℓ ≤ 0 then 1 else 0) := by
  classical
  set V : Finset ℝ := ((I.filter fun i => σ i ≠ 0).map g).toFinset with hV
  have hmemV : ∀ i ∈ I, σ i ≠ 0 → g i ∈ V := fun i hi hσ =>
    List.mem_toFinset.2 (List.mem_map.2 ⟨i, List.mem_filter.2 ⟨hi, by simpa using hσ⟩, rfl⟩)
  suffices H : ∀ n : ℕ, ∀ γ : ℝ, (V.filter fun x => γ < x).card = n →
      (D.map fun i => if γ < g i then σ i else 0).sum =
        (if ℓ ≤ (I.map fun i => if γ < g i then σ i else 0).sum then 1 else 0) -
        (if ℓ ≤ 0 then 1 else 0) from H _ γ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro γ hn
  by_cases hne : (V.filter fun x => γ < x).Nonempty
  · set γ' := (V.filter fun x => γ < x).min' hne with hγ'
    have hγ'mem := Finset.min'_mem _ hne
    rw [← hγ'] at hγ'mem
    have hγγ' : γ < γ' := (Finset.mem_filter.1 hγ'mem).2
    have key : ∀ i ∈ I, σ i ≠ 0 → (γ < g i ↔ γ' ≤ g i) := by
      intro i hi hσ
      constructor
      · intro h
        exact Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hmemV i hi hσ, h⟩)
      · intro h; linarith
    have hlt : (V.filter fun x => γ' < x).card < n := by
      rw [← hn]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨γ', hγ'mem, by simp⟩
      · intro x hx
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, lt_trans hγγ' hx.2⟩
    have ih' := ih _ hlt γ' rfl
    have h1 : (D.map fun i => if γ < g i then σ i else 0).sum =
        (D.map fun i => if γ' < g i then σ i else 0).sum +
        (D.map fun i => if g i = γ' then σ i else 0).sum := by
      rw [← wls_sum_add]
      apply wls_sum_congr
      intro i hi
      by_cases hσ : σ i = 0
      · simp [hσ]
      have hk := key i (hD i hi hσ) hσ
      by_cases hg : γ < g i
      · rcases (hk.1 hg).lt_or_eq with h3 | h3
        · simp [hg, h3, h3.ne']
        · simp [hg, h3]
      · have h2 : ¬ γ' ≤ g i := fun h => hg (hk.2 h)
        have h3 : ¬ γ' < g i := fun h => h2 h.le
        have h4 : g i ≠ γ' := fun h => h2 h.ge
        simp [hg, h3, h4]
    have h2 : (I.map fun i => if γ' ≤ g i then σ i else 0).sum =
        (I.map fun i => if γ < g i then σ i else 0).sum := by
      apply wls_sum_congr
      intro i hi
      by_cases hσ : σ i = 0
      · simp [hσ]
      have hk := key i hi hσ
      by_cases hg : γ < g i
      · simp [hg, hk.1 hg]
      · simp [hg, show ¬ γ' ≤ g i from fun h' => hg (hk.2 h')]
    rw [h1, ih', hgroup γ', h2]
    ring
  · have hz : ∀ i ∈ I, σ i ≠ 0 → ¬ γ < g i := fun i hi hσ h =>
      hne ⟨g i, Finset.mem_filter.2 ⟨hmemV i hi hσ, h⟩⟩
    have hD0 : (D.map fun i => if γ < g i then σ i else 0).sum = 0 := by
      apply wls_sum_zero
      intro i hi
      by_cases hσ : σ i = 0
      · simp [hσ]
      simp [hz i (hD i hi hσ) hσ]
    have hI0 : (I.map fun i => if γ < g i then σ i else 0).sum = 0 := by
      apply wls_sum_zero
      intro i hi
      by_cases hσ : σ i = 0
      · simp [hσ]
      simp [hz i hi hσ]
    rw [hD0, hI0]; ring

/-- **Threshold identity.** Let `I` be a finite list of steps `σᵢ [y < kᵢ]` whose heights `kᵢ`
are ordered (weakly) like reference heights `gᵢ`, and `D` a labelled list as in
`wls_threshold_strict`. Then for every `y` the labelled steps sum to `[ℓ ≤ W(y)] − [ℓ ≤ 0]`,
`W(y) = ∑ᵢ σᵢ [y < kᵢ]`. -/
theorem wls_threshold {ι : Type*} (I D : List ι) (σ : ι → ℤ) (g k : ι → ℝ) (ℓ : ℤ)
    (hD : ∀ i ∈ D, σ i ≠ 0 → i ∈ I)
    (hgroup : ∀ γ : ℝ, (D.map fun i => if g i = γ then σ i else 0).sum =
        (if ℓ ≤ (I.map fun i => if γ ≤ g i then σ i else 0).sum then 1 else 0) -
        (if ℓ ≤ (I.map fun i => if γ < g i then σ i else 0).sum then 1 else 0))
    (hmono : ∀ i ∈ I, ∀ j ∈ I, σ i ≠ 0 → σ j ≠ 0 → g i ≤ g j → k i ≤ k j) (y : ℝ) :
    (D.map fun i => if y < k i then σ i else 0).sum =
      (if ℓ ≤ (I.map fun i => if y < k i then σ i else 0).sum then 1 else 0) -
      (if ℓ ≤ 0 then 1 else 0) := by
  classical
  by_cases hex : ∃ i ∈ I, σ i ≠ 0 ∧ y < k i
  · set S : Finset ℝ := ((I.filter fun i => σ i ≠ 0 ∧ y < k i).map g).toFinset with hS
    have hmemS : ∀ i ∈ I, σ i ≠ 0 → y < k i → g i ∈ S := fun i hi hσ hy =>
      List.mem_toFinset.2 (List.mem_map.2 ⟨i, List.mem_filter.2 ⟨hi, by simp [hσ, hy]⟩, rfl⟩)
    have hSne : S.Nonempty := by
      obtain ⟨i, hi, hσ, hy⟩ := hex
      exact ⟨g i, hmemS i hi hσ hy⟩
    set γ := S.min' hSne with hγ
    obtain ⟨i0, ⟨hi0, hσ0, hy0⟩, hg0⟩ : ∃ a, (a ∈ I ∧ σ a ≠ 0 ∧ y < k a) ∧ g a = γ := by
      have := Finset.min'_mem S hSne
      rw [← hγ, hS] at this
      simpa using this
    have key : ∀ i ∈ I, σ i ≠ 0 → (y < k i ↔ γ ≤ g i) := by
      intro i hi hσ
      constructor
      · intro h; exact Finset.min'_le _ _ (hmemS i hi hσ h)
      · intro h
        have := hmono i0 hi0 i hi hσ0 hσ (hg0 ▸ h)
        linarith
    have hDk : (D.map fun i => if y < k i then σ i else 0).sum =
        (D.map fun i => if γ < g i then σ i else 0).sum +
        (D.map fun i => if g i = γ then σ i else 0).sum := by
      rw [← wls_sum_add]
      apply wls_sum_congr
      intro i hi
      by_cases hσ : σ i = 0
      · simp [hσ]
      have hk := key i (hD i hi hσ) hσ
      by_cases hy : y < k i
      · rcases (hk.1 hy).lt_or_eq with h3 | h3
        · simp [hy, h3, h3.ne']
        · simp [hy, h3]
      · have h2 : ¬ γ ≤ g i := fun h => hy (hk.2 h)
        have h3 : ¬ γ < g i := fun h => h2 h.le
        have h4 : g i ≠ γ := fun h => h2 h.ge
        simp [hy, h3, h4]
    have hIk : (I.map fun i => if y < k i then σ i else 0).sum =
        (I.map fun i => if γ ≤ g i then σ i else 0).sum := by
      apply wls_sum_congr
      intro i hi
      by_cases hσ : σ i = 0
      · simp [hσ]
      have hk := key i hi hσ
      by_cases hy : y < k i
      · simp [hy, hk.1 hy]
      · simp [hy, show ¬ γ ≤ g i from fun h' => hy (hk.2 h')]
    rw [hDk, hIk, wls_threshold_strict I D σ g ℓ hD hgroup γ, hgroup γ]
    ring
  · simp only [not_exists, not_and, not_lt] at hex
    have hD0 : (D.map fun i => if y < k i then σ i else 0).sum = 0 := by
      apply wls_sum_zero
      intro i hi
      by_cases hσ : σ i = 0
      · simp [hσ]
      simp [not_lt.2 (hex i (hD i hi hσ) hσ)]
    have hI0 : (I.map fun i => if y < k i then σ i else 0).sum = 0 := by
      apply wls_sum_zero
      intro i hi
      by_cases hσ : σ i = 0
      · simp [hσ]
      simp [not_lt.2 (hex i hi hσ)]
    rw [hD0, hI0]; ring

/-! ### Pieces and strips -/

theorem wls_cross_eq (s : (ℝ × ℝ) × (ℝ × ℝ)) (p : ℝ × ℝ) :
    wulffEdgeCrossing s.1 s.2 p =
      if p.2 < wulffEdgeHeight s.1 s.2 p.1 then wulffSegSign s p.1 else 0 := by
  unfold wulffEdgeCrossing wulffSegSign
  split_ifs <;> simp

theorem wls_chain_winding_eq (Γ : List ((ℝ × ℝ) × (ℝ × ℝ))) (p : ℝ × ℝ) :
    wulffChainWinding Γ p = (Γ.map fun s =>
      if p.2 < wulffEdgeHeight s.1 s.2 p.1 then wulffSegSign s p.1 else 0).sum := by
  unfold wulffChainWinding
  rw [List.map_congr_left fun s _ => wls_cross_eq s p]

theorem wls_sign_vert (s : (ℝ × ℝ) × (ℝ × ℝ)) (t : ℝ) (h : s.1.1 = s.2.1) :
    wulffSegSign s t = 0 := by
  simp [wulffSegSign, h]

theorem wls_sign_ne (s : (ℝ × ℝ) × (ℝ × ℝ)) (t : ℝ) (h : wulffSegSign s t ≠ 0) :
    s.1.1 ≠ s.2.1 ∧ min s.1.1 s.2.1 ≤ t ∧ t < max s.1.1 s.2.1 := by
  unfold wulffSegSign at h
  by_cases h2 : s.2.1 ≤ t <;> by_cases h1 : s.1.1 ≤ t <;>
    simp only [h1, h2, if_true, if_false] at h
  · norm_num at h
  · exact ⟨fun e => h1 (by rw [e]; exact h2), min_le_of_right_le h2,
      lt_max_of_lt_left (not_le.1 h1)⟩
  · exact ⟨fun e => h2 (by rw [← e]; exact h1), min_le_of_left_le h1,
      lt_max_of_lt_right (not_le.1 h2)⟩
  · norm_num at h

theorem wls_sign_of_mem (s : (ℝ × ℝ) × (ℝ × ℝ)) (t : ℝ) (hne : s.1.1 ≠ s.2.1)
    (h1 : min s.1.1 s.2.1 ≤ t) (h2 : t < max s.1.1 s.2.1) : wulffSegSign s t = wulffSegDir s := by
  unfold wulffSegSign wulffSegDir
  rw [if_neg hne]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [min_eq_left h.le] at h1; rw [max_eq_right h.le] at h2
    simp [h1, not_le.2 h2, not_lt.2 h.le]
  · rw [min_eq_right h.le] at h1; rw [max_eq_left h.le] at h2
    simp [h1, not_le.2 h2, h]

theorem wls_dir_nonvert (s : (ℝ × ℝ) × (ℝ × ℝ)) (hne : s.1.1 ≠ s.2.1) :
    wulffSegDir s = 1 ∨ wulffSegDir s = -1 := by
  unfold wulffSegDir
  rw [if_neg hne]
  split_ifs <;> simp

theorem wls_mid_swap (s : (ℝ × ℝ) × (ℝ × ℝ)) : wulffSegMid s.swap = wulffSegMid s := by
  simp [wulffSegMid, add_comm]

theorem wls_sign_swap (s : (ℝ × ℝ) × (ℝ × ℝ)) (t : ℝ) :
    wulffSegSign s.swap t = -wulffSegSign s t := by
  unfold wulffSegSign
  simp only [Prod.fst_swap, Prod.snd_swap]
  ring

theorem wls_dir_swap (s : (ℝ × ℝ) × (ℝ × ℝ)) : wulffSegDir s.swap = -wulffSegDir s := by
  unfold wulffSegDir
  simp only [Prod.fst_swap, Prod.snd_swap]
  by_cases h : s.1.1 = s.2.1
  · rw [if_pos h.symm, if_pos h]; ring
  · rw [if_neg (Ne.symm h), if_neg h]
    rcases lt_or_gt_of_ne h with h' | h'
    · simp [h', not_lt.2 h'.le]
    · simp [h', not_lt.2 h'.le]

theorem wls_net_swap (P : List ((ℝ × ℝ) × (ℝ × ℝ))) (s : (ℝ × ℝ) × (ℝ × ℝ)) :
    wulffSegNet P s.swap = -wulffSegNet P s := by
  simp only [wulffSegNet, Prod.swap_swap]
  ring

theorem wls_swap_ne (s : (ℝ × ℝ) × (ℝ × ℝ)) (hne : s.1.1 ≠ s.2.1) : s.swap ≠ s := by
  intro h
  apply hne
  have := congrArg (fun x : (ℝ × ℝ) × (ℝ × ℝ) => x.1.1) h
  simp only [Prod.fst_swap] at this
  exact this.symm

theorem wls_mid_height (s : (ℝ × ℝ) × (ℝ × ℝ)) (hne : s.1.1 ≠ s.2.1) :
    wulffEdgeHeight s.1 s.2 (wulffSegMid s).1 = (wulffSegMid s).2 := by
  unfold wulffEdgeHeight wulffSegMid
  have : s.2.1 - s.1.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  field_simp
  ring

theorem wls_mid_fst (s : (ℝ × ℝ) × (ℝ × ℝ)) :
    (wulffSegMid s).1 = (min s.1.1 s.2.1 + max s.1.1 s.2.1) / 2 := by
  simp [wulffSegMid, min_add_max]

theorem wls_min_mem (X : List ℝ) (a b : ℝ) (ha : a ∈ X) (hb : b ∈ X) : min a b ∈ X := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem wls_max_mem (X : List ℝ) (a b : ℝ) (ha : a ∈ X) (hb : b ∈ X) : max a b ∈ X := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

/-- Two pieces whose half-open abscissa ranges share a point have the same range. -/
theorem wls_same_strip (P : List ((ℝ × ℝ) × (ℝ × ℝ))) (X : List ℝ)
    (hX1 : ∀ s ∈ P, s.1.1 ∈ X ∧ s.2.1 ∈ X)
    (hX2 : ∀ s ∈ P, ∀ x ∈ X, ¬ (min s.1.1 s.2.1 < x ∧ x < max s.1.1 s.2.1))
    (s s' : (ℝ × ℝ) × (ℝ × ℝ)) (hs : s ∈ P) (hs' : s' ∈ P) (t : ℝ)
    (h1 : min s.1.1 s.2.1 ≤ t) (h2 : t < max s.1.1 s.2.1)
    (h1' : min s'.1.1 s'.2.1 ≤ t) (h2' : t < max s'.1.1 s'.2.1) :
    min s.1.1 s.2.1 = min s'.1.1 s'.2.1 ∧ max s.1.1 s.2.1 = max s'.1.1 s'.2.1 := by
  have ma := wls_min_mem X _ _ (hX1 s hs).1 (hX1 s hs).2
  have ma' := wls_min_mem X _ _ (hX1 s' hs').1 (hX1 s' hs').2
  have mb := wls_max_mem X _ _ (hX1 s hs).1 (hX1 s hs).2
  have mb' := wls_max_mem X _ _ (hX1 s' hs').1 (hX1 s' hs').2
  have e1 : min s.1.1 s.2.1 = min s'.1.1 s'.2.1 := by
    rcases lt_trichotomy (min s.1.1 s.2.1) (min s'.1.1 s'.2.1) with h | h | h
    · exact absurd ⟨h, lt_of_le_of_lt h1' h2⟩ (hX2 s hs _ ma')
    · exact h
    · exact absurd ⟨h, lt_of_le_of_lt h1 h2'⟩ (hX2 s' hs' _ ma)
  refine ⟨e1, ?_⟩
  rcases lt_trichotomy (max s.1.1 s.2.1) (max s'.1.1 s'.2.1) with h | h | h
  · exact absurd ⟨by rw [← e1]; exact lt_of_le_of_lt h1 h2, h⟩ (hX2 s' hs' _ mb)
  · exact h
  · exact absurd ⟨by rw [e1]; exact lt_of_le_of_lt h1' h2', h⟩ (hX2 s hs _ mb')

theorem wls_same_strip_sign (P : List ((ℝ × ℝ) × (ℝ × ℝ))) (X : List ℝ)
    (hX1 : ∀ s ∈ P, s.1.1 ∈ X ∧ s.2.1 ∈ X)
    (hX2 : ∀ s ∈ P, ∀ x ∈ X, ¬ (min s.1.1 s.2.1 < x ∧ x < max s.1.1 s.2.1))
    (s s' : (ℝ × ℝ) × (ℝ × ℝ)) (hs : s ∈ P) (hs' : s' ∈ P) (t : ℝ)
    (hσ : wulffSegSign s t ≠ 0) (hσ' : wulffSegSign s' t ≠ 0) :
    min s.1.1 s.2.1 = min s'.1.1 s'.2.1 ∧ max s.1.1 s.2.1 = max s'.1.1 s'.2.1 := by
  obtain ⟨-, h1, h2⟩ := wls_sign_ne s t hσ
  obtain ⟨-, h1', h2'⟩ := wls_sign_ne s' t hσ'
  exact wls_same_strip P X hX1 hX2 s s' hs hs' t h1 h2 h1' h2'

theorem wls_sum_ite_eq (l : List ((ℝ × ℝ) × (ℝ × ℝ))) (x : (ℝ × ℝ) × (ℝ × ℝ)) (c : ℤ) :
    (l.map fun s => if s = x then c else 0).sum = (l.count x : ℤ) * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.count_cons]
    by_cases h : a = x <;> simp [h] <;> ring

theorem wls_count_nodup (l : List ((ℝ × ℝ) × (ℝ × ℝ))) (hl : l.Nodup) (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    (l.count x : ℤ) = if x ∈ l then 1 else 0 := by
  split_ifs with h
  · rw [List.count_eq_one_of_mem hl h]; simp
  · rw [List.count_eq_zero_of_not_mem h]; simp

theorem wls_level_sub (P : List ((ℝ × ℝ) × (ℝ × ℝ))) (ℓ : ℤ) :
    ∀ s ∈ wulffLevelChain P ℓ, s ∈ P := fun _ hs =>
  List.mem_dedup.1 (List.mem_of_mem_filter hs)

theorem wls_level_nodup (P : List ((ℝ × ℝ) × (ℝ × ℝ))) (ℓ : ℤ) :
    (wulffLevelChain P ℓ).Nodup :=
  (List.nodup_dedup P).filter _

theorem wls_level_mem (P : List ((ℝ × ℝ) × (ℝ × ℝ))) (ℓ : ℤ) (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    x ∈ wulffLevelChain P ℓ ↔ x ∈ P ∧ (0 < wulffSegNet P x ∧
      min (wulffChainWinding P (wulffSegMid x))
          (wulffChainWinding P (wulffSegMid x) + wulffSegDir x * wulffSegNet P x) < ℓ ∧
      ℓ ≤ max (wulffChainWinding P (wulffSegMid x))
          (wulffChainWinding P (wulffSegMid x) + wulffSegDir x * wulffSegNet P x)) := by
  unfold wulffLevelChain
  simp only [List.mem_filter, List.mem_dedup, decide_eq_true_eq]

/-- Contribution of the pieces at one height `γ` to the level chain `ℓ`, at abscissa `t`. -/
theorem wls_group (P : List ((ℝ × ℝ) × (ℝ × ℝ))) (hP : WulffStripRefined P) (ℓ : ℤ)
    (t γ : ℝ) :
    ((wulffLevelChain P ℓ).map fun s =>
        if (wulffSegMid s).2 = γ then wulffSegSign s t else 0).sum =
      (if ℓ ≤ (P.map fun s => if γ ≤ (wulffSegMid s).2 then wulffSegSign s t else 0).sum
        then 1 else 0) -
      (if ℓ ≤ (P.map fun s => if γ < (wulffSegMid s).2 then wulffSegSign s t else 0).sum
        then 1 else 0) := by
  classical
  obtain ⟨X, hX1, hX2, hS, -, -⟩ := hP
  have hDP := wls_level_sub P ℓ
  by_cases hex : ∃ s0 ∈ P, wulffSegSign s0 t ≠ 0 ∧ (wulffSegMid s0).2 = γ
  · obtain ⟨s0, hs0, hσ0, hg0⟩ := hex
    obtain ⟨hne0, hm0, hM0⟩ := wls_sign_ne s0 t hσ0
    have hsig0 : wulffSegSign s0 t = wulffSegDir s0 := wls_sign_of_mem s0 t hne0 hm0 hM0
    have hlt0 : min s0.1.1 s0.2.1 < max s0.1.1 s0.2.1 := lt_of_le_of_lt hm0 hM0
    have F1 : ∀ s ∈ P, wulffSegSign s t ≠ 0 → (wulffSegMid s).2 = γ →
        s = s0 ∨ s = s0.swap := by
      intro s hs hσ hg
      obtain ⟨e1, e2⟩ := wls_same_strip_sign P X hX1 hX2 s0 s hs0 hs t hσ0 hσ
      exact (hS s0 hs0 s hs hne0 e1 e2).1 (hg0.trans hg.symm)
    have hswap_ne : s0.swap ≠ s0 := wls_swap_ne s0 hne0
    have T : ∀ s ∈ P, (if (wulffSegMid s).2 = γ then wulffSegSign s t else 0) =
        (if s = s0 then wulffSegDir s0 else 0) + (if s = s0.swap then -wulffSegDir s0 else 0) := by
      intro s hs
      by_cases e0 : s = s0
      · rw [e0]; simp [hg0, hsig0, Ne.symm hswap_ne]
      by_cases e1 : s = s0.swap
      · rw [e1]; simp [wls_mid_swap, hg0, wls_sign_swap, hsig0, hswap_ne]
      · rw [if_neg e0, if_neg e1]
        split_ifs with hg
        · by_contra hσ
          rcases F1 s hs hσ hg with h | h
          · exact e0 h
          · exact e1 h
        · simp
    have hgP : (P.map fun s => if (wulffSegMid s).2 = γ then wulffSegSign s t else 0).sum =
        wulffSegDir s0 * wulffSegNet P s0 := by
      rw [wls_sum_congr P _ _ T, wls_sum_add, wls_sum_ite_eq, wls_sum_ite_eq]
      unfold wulffSegNet; ring
    have hgD : ((wulffLevelChain P ℓ).map fun s =>
        if (wulffSegMid s).2 = γ then wulffSegSign s t else 0).sum =
        ((wulffLevelChain P ℓ).count s0 : ℤ) * wulffSegDir s0 +
          ((wulffLevelChain P ℓ).count s0.swap : ℤ) * -wulffSegDir s0 := by
      rw [wls_sum_congr _ _ _ (fun s hs => T s (hDP s hs)), wls_sum_add, wls_sum_ite_eq,
        wls_sum_ite_eq]
    have F2 : (P.map fun s => if γ < (wulffSegMid s).2 then wulffSegSign s t else 0).sum =
        wulffChainWinding P (wulffSegMid s0) := by
      rw [wls_chain_winding_eq]
      apply wls_sum_congr
      intro s hs
      have hm1 : min s0.1.1 s0.2.1 < (wulffSegMid s0).1 := by rw [wls_mid_fst]; linarith
      have hm2 : (wulffSegMid s0).1 < max s0.1.1 s0.2.1 := by rw [wls_mid_fst]; linarith
      by_cases hσ : wulffSegSign s t = 0
      · have hσm : wulffSegSign s (wulffSegMid s0).1 = 0 := by
          by_contra hσm
          have hσ0m : wulffSegSign s0 (wulffSegMid s0).1 ≠ 0 := by
            rw [wls_sign_of_mem s0 _ hne0 hm1.le hm2]
            rcases wls_dir_nonvert s0 hne0 with h | h <;> rw [h] <;> norm_num
          obtain ⟨e1, e2⟩ := wls_same_strip_sign P X hX1 hX2 s0 s hs0 hs _ hσ0m hσm
          obtain ⟨hne, -, -⟩ := wls_sign_ne s _ hσm
          rw [wls_sign_of_mem s t hne (e1 ▸ hm0) (e2 ▸ hM0)] at hσ
          rcases wls_dir_nonvert s hne with h | h <;> rw [h] at hσ <;> norm_num at hσ
        simp [hσ, hσm]
      · obtain ⟨e1, e2⟩ := wls_same_strip_sign P X hX1 hX2 s0 s hs0 hs t hσ0 hσ
        obtain ⟨hne, -, -⟩ := wls_sign_ne s t hσ
        have hmid : (wulffSegMid s0).1 = (wulffSegMid s).1 := by
          rw [wls_mid_fst, wls_mid_fst, e1, e2]
        have hs1 : wulffSegSign s (wulffSegMid s0).1 = wulffSegSign s t := by
          rw [wls_sign_of_mem s t hne (e1 ▸ hm0) (e2 ▸ hM0),
            wls_sign_of_mem s _ hne (e1 ▸ hm1.le) (e2 ▸ hm2)]
        rw [hs1, hmid, wls_mid_height s hne, hg0]
    have F3 : (P.map fun s => if γ ≤ (wulffSegMid s).2 then wulffSegSign s t else 0).sum =
        wulffChainWinding P (wulffSegMid s0) + wulffSegDir s0 * wulffSegNet P s0 := by
      rw [← F2, ← hgP, ← wls_sum_add]
      apply wls_sum_congr
      intro s _
      by_cases h1 : γ < (wulffSegMid s).2
      · simp [h1, h1.le, h1.ne']
      · by_cases h2 : (wulffSegMid s).2 = γ
        · simp [h2]
        · have h3 : ¬ γ ≤ (wulffSegMid s).2 := fun h => h1 (lt_of_le_of_ne h (Ne.symm h2))
          simp [h1, h2, h3]
    have hsw : 0 < -wulffSegNet P s0 → s0.swap ∈ P := by
      intro h
      unfold wulffSegNet at h
      exact List.count_pos_iff.1 (by omega)
    rw [hgD, F3, F2, wls_count_nodup _ (wls_level_nodup P ℓ),
      wls_count_nodup _ (wls_level_nodup P ℓ)]
    simp only [wls_level_mem, wls_mid_swap, wls_dir_swap, wls_net_swap, hs0, true_and]
    have hd := wls_dir_nonvert s0 hne0
    generalize wulffSegNet P s0 = n at *
    generalize wulffChainWinding P (wulffSegMid s0) = A at *
    generalize wulffSegDir s0 = d at *
    by_cases hn : 0 < -n
    · simp only [hsw hn, true_and]
      rcases hd with hd | hd <;> subst hd <;> split_ifs <;> omega
    · have : ¬ (s0.swap ∈ P ∧ 0 < -n ∧ min A (A + -d * -n) < ℓ ∧ ℓ ≤ max A (A + -d * -n)) :=
        fun h => hn h.2.1
      rw [if_neg this]
      rcases hd with hd | hd <;> subst hd <;> split_ifs <;> omega
  · simp only [not_exists, not_and] at hex
    have hD0 : ((wulffLevelChain P ℓ).map fun s =>
        if (wulffSegMid s).2 = γ then wulffSegSign s t else 0).sum = 0 := by
      apply wls_sum_zero
      intro s hs
      split_ifs with hg
      · by_contra hσ
        exact hex s (hDP s hs) hσ hg
      · rfl
    have hI : (P.map fun s => if γ ≤ (wulffSegMid s).2 then wulffSegSign s t else 0).sum =
        (P.map fun s => if γ < (wulffSegMid s).2 then wulffSegSign s t else 0).sum := by
      apply wls_sum_congr
      intro s hs
      by_cases h1 : γ < (wulffSegMid s).2
      · simp [h1, h1.le]
      · by_cases h2 : γ ≤ (wulffSegMid s).2
        · have h3 : (wulffSegMid s).2 = γ := le_antisymm (not_lt.1 h1) h2
          rw [if_pos h2, if_neg h1]
          by_contra hσ
          exact hex s hs hσ h3
        · simp [h1, h2]
    rw [hD0, hI]; ring

/-- **Level winding identity (`wulff_level_chain_winding`).** For a strip-refined chain `P`, the winding number of
the level chain `ℓ` is `[ℓ ≤ w_P] − [ℓ ≤ 0]` at every point. -/
theorem wulff_level_chain_winding (P : List ((ℝ × ℝ) × (ℝ × ℝ))) (hP : WulffStripRefined P)
    (ℓ : ℤ) (p : ℝ × ℝ) :
    wulffChainWinding (wulffLevelChain P ℓ) p =
      (if ℓ ≤ wulffChainWinding P p then 1 else 0) - (if ℓ ≤ 0 then 1 else 0) := by
  rw [wls_chain_winding_eq, wls_chain_winding_eq]
  obtain ⟨X, hX1, hX2, hS, -, -⟩ := id hP
  refine wls_threshold P (wulffLevelChain P ℓ) (fun s => wulffSegSign s p.1)
    (fun s => (wulffSegMid s).2) (fun s => wulffEdgeHeight s.1 s.2 p.1) ℓ
    (fun s hs _ => wls_level_sub P ℓ s hs) (fun γ => wls_group P hP ℓ p.1 γ) ?_ p.2
  intro s hs s' hs' hσ hσ' hle
  obtain ⟨e1, e2⟩ := wls_same_strip_sign P X hX1 hX2 s s' hs hs' p.1 hσ hσ'
  obtain ⟨hne, h1, h2⟩ := wls_sign_ne s p.1 hσ
  exact (hS s hs s' hs' hne e1 e2).2 hle p.1 h1 h2.le

/-! ### Balance of the level chains -/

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

theorem wls_count_map (l : List ((ℝ × ℝ) × (ℝ × ℝ))) (f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)
    (v : ℝ × ℝ) : (((l.map f).count v : ℕ) : ℤ) = (l.map fun s => if f s = v then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.count_cons, ← ih]
    by_cases h : f a = v <;> simp [h] <;> ring

theorem wls_sum_sub {ι : Type*} (l : List ι) (f g : ι → ℤ) :
    (l.map fun i => f i - g i).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem wls_gap (c : ℝ) : ∀ H : List ℝ, ∃ δ > 0, ∀ e ∈ H, e ≠ c → δ ≤ |e - c|
  | [] => ⟨1, one_pos, fun _ h => by simp at h⟩
  | e :: H => by
    obtain ⟨δ, hδ, h⟩ := wls_gap c H
    by_cases he : e = c
    · exact ⟨δ, hδ, fun e' he' hne => by
        rcases List.mem_cons.1 he' with rfl | he'
        · exact absurd he hne
        · exact h e' he' hne⟩
    · refine ⟨min δ |e - c|, lt_min hδ (abs_pos.2 (sub_ne_zero.2 he)), fun e' he' hne => ?_⟩
      rcases List.mem_cons.1 he' with rfl | he'
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h e' he' hne)

/-- **Balance criterion.** If, on every vertical line and for all but finitely many heights `y`,
the start points above `y` and the end points above `y` are equally many, the chain is balanced. -/
theorem wls_balanced_of (Γ : List ((ℝ × ℝ) × (ℝ × ℝ))) (B : ℝ → List ℝ)
    (h : ∀ t0 y, y ∉ B t0 → (Γ.map fun s => wlsPhi s t0 y).sum = 0) :
    WulffChainBalanced Γ := by
  classical
  unfold WulffChainBalanced
  rw [List.perm_iff_count]
  intro v
  obtain ⟨δ, hδ, hgap⟩ := wls_gap v.2 ((Γ.map fun s => s.1.2) ++ (Γ.map fun s => s.2.2))
  obtain ⟨y1, hy1, hy1B⟩ := (Set.Ioo_infinite (show v.2 - δ < v.2 by linarith)).exists_notMem_finset
    (B v.1).toFinset
  obtain ⟨y2, hy2, hy2B⟩ := (Set.Ioo_infinite (show v.2 < v.2 + δ by linarith)).exists_notMem_finset
    (B v.1).toFinset
  have h1 := h v.1 y1 (by simpa using hy1B)
  have h2 := h v.1 y2 (by simpa using hy2B)
  have key : ∀ e : ℝ × ℝ, e.2 ∈ (Γ.map fun s => s.1.2) ++ (Γ.map fun s => s.2.2) →
      (if e = v then (1 : ℤ) else 0) =
        (if e.1 = v.1 ∧ y1 < e.2 then 1 else 0) - (if e.1 = v.1 ∧ y2 < e.2 then 1 else 0) := by
    intro e he
    obtain ⟨hy1a, hy1b⟩ := hy1
    obtain ⟨hy2a, hy2b⟩ := hy2
    by_cases hc : e.2 = v.2
    · by_cases h1 : e.1 = v.1
      · have : e = v := Prod.ext h1 hc
        simp [this, hy1b, not_lt.2 hy2a.le]
      · have : e ≠ v := fun h => h1 (h ▸ rfl)
        simp [this, h1]
    · have hne : e ≠ v := fun h => hc (h ▸ rfl)
      have hd := hgap e.2 he hc
      rw [if_neg hne]
      rcases le_or_gt e.2 v.2 with h3 | h3
      · have : e.2 ≤ v.2 - δ := by
          rw [abs_of_nonpos (by linarith)] at hd; linarith
        simp [not_lt.2 (show e.2 ≤ y1 by linarith), not_lt.2 (show e.2 ≤ y2 by linarith)]
      · have : v.2 + δ ≤ e.2 := by
          rw [abs_of_pos (by linarith)] at hd; linarith
        simp [show y1 < e.2 by linarith, show y2 < e.2 by linarith]
  have hc1 := wls_count_map Γ Prod.fst v
  have hc2 := wls_count_map Γ Prod.snd v
  have hterm : ∀ s ∈ Γ, (if s.1 = v then (1 : ℤ) else 0) - (if s.2 = v then 1 else 0) =
      wlsPhi s v.1 y1 - wlsPhi s v.1 y2 := by
    intro s hs
    rw [key s.1 (List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩)),
      key s.2 (List.mem_append_right _ (List.mem_map.2 ⟨s, hs, rfl⟩))]
    unfold wlsPhi; ring
  have h3 := wls_sum_congr Γ _ _ hterm
  rw [wls_sum_sub, wls_sum_sub, h1, h2, ← hc1, ← hc2] at h3
  have h4 : (((Γ.map Prod.fst).count v : ℕ) : ℤ) = ((Γ.map Prod.snd).count v : ℕ) := by linarith
  exact_mod_cast h4

theorem wls_phi_decomp (s : (ℝ × ℝ) × (ℝ × ℝ)) (t0 y : ℝ) :
    wlsPhi s t0 y = wlsCrossL s t0 y - wulffEdgeCrossing s.1 s.2 (t0, y) - wlsJv s t0 y := by
  rw [wls_cross_eq]
  unfold wlsPhi wlsCrossL wlsJv wulffSegSign
  dsimp only
  rcases lt_trichotomy s.1.1 t0 with h1 | h1 | h1 <;>
    rcases lt_trichotomy s.2.1 t0 with h2 | h2 | h2
  · simp [h1, h2, h1.le, h2.le, h1.ne, h2.ne]
  · subst h2
    simp [h1, h1.le, h1.ne, wwn_height_right s.1 s.2 h1.ne]
    split_ifs <;> simp
  · simp [h1, h1.le, h1.ne, h2.ne', not_lt.2 h2.le, not_le.2 h2]
  · subst h1
    simp [h2, h2.le, h2.ne, wwn_height_left]
  · subst h1
    simp [h2]
  · subst h1
    simp [h2.ne', not_lt.2 h2.le, not_le.2 h2, wwn_height_left]
    split_ifs <;> simp
  · simp [h1.ne', not_lt.2 h1.le, not_le.2 h1, h2, h2.le, h2.ne]
  · subst h2
    simp [h1.ne', not_lt.2 h1.le, not_le.2 h1, wwn_height_right s.1 s.2 h1.ne']
  · simp [h1.ne', not_lt.2 h1.le, not_le.2 h1, h2.ne', not_lt.2 h2.le, not_le.2 h2]

theorem wls_crossL_eventually (s : (ℝ × ℝ) × (ℝ × ℝ)) (t0 y : ℝ)
    (hy : y ≠ wulffEdgeHeight s.1 s.2 t0) :
    ∀ᶠ t in 𝓝[<] t0, wulffEdgeCrossing s.1 s.2 (t, y) = wlsCrossL s t0 y := by
  have hlt : ∀ᶠ t in 𝓝[<] t0, t < t0 := self_mem_nhdsWithin
  have hb : ∀ c : ℝ, ∀ᶠ t in 𝓝[<] t0, (c ≤ t ↔ c < t0) := by
    intro c
    by_cases hc : c < t0
    · have : ∀ᶠ t in 𝓝[<] t0, c < t := (lt_mem_nhds hc).filter_mono nhdsWithin_le_nhds
      filter_upwards [this] with t ht
      exact ⟨fun _ => hc, fun _ => ht.le⟩
    · filter_upwards [hlt] with t ht
      exact ⟨fun h => absurd (lt_of_le_of_lt h ht) hc, fun h => absurd h hc⟩
  have hh : ∀ᶠ t in 𝓝[<] t0,
      (y < wulffEdgeHeight s.1 s.2 t ↔ y < wulffEdgeHeight s.1 s.2 t0) := by
    have hc : Tendsto (wulffEdgeHeight s.1 s.2) (𝓝 t0) (𝓝 (wulffEdgeHeight s.1 s.2 t0)) :=
      (wwn_height_cont s.1 s.2).continuousAt
    rcases lt_or_gt_of_ne hy with h | h
    · exact ((hc.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds).mono
        fun t ht => ⟨fun _ => h, fun _ => ht⟩
    · exact ((hc.eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds).mono
        fun t ht => ⟨fun h' => absurd (lt_trans h' ht) (lt_irrefl _),
          fun h' => absurd h' (not_lt.2 h.le)⟩
  filter_upwards [hh, hb s.1.1, hb s.2.1] with t h1 h2 h3
  rw [wls_cross_eq]
  unfold wlsCrossL wulffSegSign
  dsimp only
  simp only [h1, h2, h3]

theorem wls_phi_zero_of_balanced (P : List ((ℝ × ℝ) × (ℝ × ℝ))) (hbal : WulffChainBalanced P)
    (t0 y : ℝ) : (P.map fun s => wlsPhi s t0 y).sum = 0 := by
  unfold wlsPhi
  rw [wls_sum_sub, sub_eq_zero]
  have := (hbal.map fun v : ℝ × ℝ => if v.1 = t0 ∧ y < v.2 then (1 : ℤ) else 0).sum_eq
  simpa [List.map_map, Function.comp_def] using this

theorem wls_jv_swap (s : (ℝ × ℝ) × (ℝ × ℝ)) (t0 y : ℝ) : wlsJv s.swap t0 y = -wlsJv s t0 y := by
  unfold wlsJv
  simp only [Prod.fst_swap, Prod.snd_swap, and_comm]
  split_ifs <;> ring

theorem wls_jv_ne (s : (ℝ × ℝ) × (ℝ × ℝ)) (t0 y : ℝ) (h : wlsJv s t0 y ≠ 0)
    (h1 : y ≠ s.1.2) (h2 : y ≠ s.2.2) :
    s.1.1 = t0 ∧ s.2.1 = t0 ∧ min s.1.2 s.2.2 < y ∧ y < max s.1.2 s.2.2 ∧
      wlsJv s t0 y = wulffSegDir s := by
  have hc : s.1.1 = t0 ∧ s.2.1 = t0 := by
    by_contra hc
    apply h
    unfold wlsJv
    rw [if_neg hc]
  have hv : s.1.1 = s.2.1 := hc.1.trans hc.2.symm
  have hJ : wlsJv s t0 y = (if y < s.2.2 then 1 else 0) - (if y < s.1.2 then 1 else 0) := by
    unfold wlsJv; rw [if_pos hc]
  have hD : wulffSegDir s = (if s.1.2 < s.2.2 then 1 else 0) - (if s.2.2 < s.1.2 then 1 else 0) := by
    unfold wulffSegDir; rw [if_pos hv]
  rw [hJ] at h ⊢
  rw [hD]
  refine ⟨hc.1, hc.2, ?_⟩
  rcases lt_or_gt_of_ne h1 with k1 | k1 <;> rcases lt_or_gt_of_ne h2 with k2 | k2
  · simp [k1, k2] at h
  · refine ⟨min_lt_of_right_lt k2, lt_max_of_lt_left k1, ?_⟩
    simp [k1, not_lt.2 k2.le, show s.2.2 < s.1.2 by linarith,
      not_lt.2 (show s.2.2 ≤ s.1.2 by linarith)]
  · refine ⟨min_lt_of_left_lt k1, lt_max_of_lt_right k2, ?_⟩
    simp [k2, not_lt.2 k1.le, show s.1.2 < s.2.2 by linarith,
      not_lt.2 (show s.1.2 ≤ s.2.2 by linarith)]
  · simp [not_lt.2 k1.le, not_lt.2 k2.le] at h

theorem wls_dir_vert (s : (ℝ × ℝ) × (ℝ × ℝ)) (hv : s.1.1 = s.2.1) (hne : s.1.2 ≠ s.2.2) :
    wulffSegDir s = 1 ∨ wulffSegDir s = -1 := by
  unfold wulffSegDir
  rw [if_pos hv]
  rcases lt_or_gt_of_ne hne with h | h
  · simp [h, not_lt.2 h.le]
  · simp [h, not_lt.2 h.le]

theorem wls_swap_ne' (s : (ℝ × ℝ) × (ℝ × ℝ)) (hne : s.1.2 ≠ s.2.2) : s.swap ≠ s := by
  intro h
  apply hne
  have := congrArg (fun x : (ℝ × ℝ) × (ℝ × ℝ) => x.1.2) h
  simp only [Prod.fst_swap] at this
  exact this.symm

theorem wls_ne_of_between (a b y : ℝ) (h1 : min a b < y) (h2 : y < max a b) : a ≠ b := by
  intro h; subst h; simp only [min_self, max_self] at h1 h2; linarith

theorem wls_between_iff (lo hi e y m : ℝ) (he : ¬ (lo < e ∧ e < hi)) (hy : lo < y ∧ y < hi)
    (hm : lo < m ∧ m < hi) : (y < e ↔ m < e) := by
  by_cases h : e ≤ lo
  · exact ⟨fun h' => absurd (lt_of_lt_of_le h' h) (not_lt.2 hy.1.le),
      fun h' => absurd (lt_of_lt_of_le h' h) (not_lt.2 hm.1.le)⟩
  · have : hi ≤ e := by
      by_contra h''
      exact he ⟨not_le.1 h, not_le.1 h''⟩
    exact ⟨fun _ => lt_of_lt_of_le hm.2 this, fun _ => lt_of_lt_of_le hy.2 this⟩

/-- On a vertical piece the winding number is constant (it is the value just right of it). -/
theorem wls_vert_const (P : List ((ℝ × ℝ) × (ℝ × ℝ))) (hP : WulffStripRefined P)
    (s0 : (ℝ × ℝ) × (ℝ × ℝ)) (hs0 : s0 ∈ P) (hv : s0.1.1 = s0.2.1) (y : ℝ)
    (hy : min s0.1.2 s0.2.2 < y ∧ y < max s0.1.2 s0.2.2) :
    wulffChainWinding P (s0.1.1, y) = wulffChainWinding P (wulffSegMid s0) := by
  obtain ⟨X, hX1, hX2, -, -, hV2⟩ := hP
  have hmid : wulffSegMid s0 = (s0.1.1, (s0.1.2 + s0.2.2) / 2) := by
    unfold wulffSegMid; rw [← hv]; congr 1; ring
  have hm : min s0.1.2 s0.2.2 < (s0.1.2 + s0.2.2) / 2 ∧ (s0.1.2 + s0.2.2) / 2 < max s0.1.2 s0.2.2 := by
    have := min_le_max (a := s0.1.2) (b := s0.2.2)
    have hlt : min s0.1.2 s0.2.2 < max s0.1.2 s0.2.2 := lt_trans hy.1 hy.2
    have := min_add_max s0.1.2 s0.2.2
    constructor <;> linarith
  rw [hmid, wls_chain_winding_eq, wls_chain_winding_eq]
  apply wls_sum_congr
  intro s hs
  dsimp only
  by_cases hσ : wulffSegSign s s0.1.1 = 0
  · simp [hσ]
  obtain ⟨hne, h1, h2⟩ := wls_sign_ne s _ hσ
  have ht0 : s0.1.1 ∈ X := (hX1 s0 hs0).1
  have hmin : min s.1.1 s.2.1 = s0.1.1 := by
    by_contra h
    exact hX2 s hs _ ht0 ⟨lt_of_le_of_ne h1 h, h2⟩
  rcases min_choice s.1.1 s.2.1 with hc | hc
  · have he : s.1.1 = s0.1.1 := hc.symm.trans hmin
    have hV := hV2 s0 hs0 s hs hv s.1 (by simp) he
    rw [← he, wwn_height_left]
    simp only [wls_between_iff _ _ _ y _ hV hy hm]
  · have he : s.2.1 = s0.1.1 := hc.symm.trans hmin
    have hV := hV2 s0 hs0 s hs hv s.2 (by simp) he
    rw [← he, wwn_height_right s.1 s.2 hne]
    simp only [wls_between_iff _ _ _ y _ hV hy hm]

/-- **Balance of the level chains (`wulff_level_chain_balanced`).** For a balanced strip-refined chain, every level
chain is balanced. -/
theorem wulff_level_chain_balanced (P : List ((ℝ × ℝ) × (ℝ × ℝ))) (hP : WulffStripRefined P)
    (hbal : WulffChainBalanced P) (ℓ : ℤ) : WulffChainBalanced (wulffLevelChain P ℓ) := by
  classical
  obtain ⟨X, hX1, hX2, hS, hV1, hV2⟩ := id hP
  apply wls_balanced_of _ fun t0 => (P.map fun s => wulffEdgeHeight s.1 s.2 t0) ++
    (P.map fun s => s.1.2) ++ (P.map fun s => s.2.2)
  intro t0 y hy
  have hyh : ∀ s ∈ P, y ≠ wulffEdgeHeight s.1 s.2 t0 := fun s hs h =>
    hy (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨s, hs, h.symm⟩)))
  have hy1 : ∀ s ∈ P, y ≠ s.1.2 := fun s hs h =>
    hy (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨s, hs, h.symm⟩)))
  have hy2 : ∀ s ∈ P, y ≠ s.2.2 := fun s hs h =>
    hy (List.mem_append_right _ (List.mem_map.2 ⟨s, hs, h.symm⟩))
  have hDP := wls_level_sub P ℓ
  have hdec : ∀ l : List ((ℝ × ℝ) × (ℝ × ℝ)), (l.map fun s => wlsPhi s t0 y).sum =
      (l.map fun s => wlsCrossL s t0 y).sum - wulffChainWinding l (t0, y) -
        (l.map fun s => wlsJv s t0 y).sum := by
    intro l
    rw [wulffChainWinding, ← wls_sum_sub, ← wls_sum_sub]
    exact wls_sum_congr l _ _ fun s _ => wls_phi_decomp s t0 y
  have hev : ∀ᶠ t in 𝓝[<] t0, ∀ s ∈ {s | s ∈ P},
      wulffEdgeCrossing s.1 s.2 (t, y) = wlsCrossL s t0 y :=
    (Filter.eventually_all_finite P.finite_toSet).2 fun s hs =>
      wls_crossL_eventually s t0 y (hyh s hs)
  obtain ⟨t, ht⟩ := hev.exists
  have hLP : (P.map fun s => wlsCrossL s t0 y).sum = wulffChainWinding P (t, y) := by
    unfold wulffChainWinding
    exact wls_sum_congr P _ _ fun s hs => (ht s hs).symm
  have hLD : ((wulffLevelChain P ℓ).map fun s => wlsCrossL s t0 y).sum =
      wulffChainWinding (wulffLevelChain P ℓ) (t, y) := by
    unfold wulffChainWinding
    exact wls_sum_congr _ _ _ fun s hs => (ht s (hDP s hs)).symm
  have hP0 := hdec P
  rw [wls_phi_zero_of_balanced P hbal] at hP0
  rw [hdec, hLD, wulff_level_chain_winding P hP ℓ, wulff_level_chain_winding P hP ℓ, ← hLP]
  by_cases hex : ∃ s0 ∈ P, wlsJv s0 t0 y ≠ 0
  · obtain ⟨s0, hs0, hJ0⟩ := hex
    obtain ⟨ha0, hb0, hlo0, hhi0, hJd⟩ := wls_jv_ne s0 t0 y hJ0 (hy1 s0 hs0) (hy2 s0 hs0)
    have hv0 : s0.1.1 = s0.2.1 := ha0.trans hb0.symm
    have hne0 : s0.1.2 ≠ s0.2.2 := wls_ne_of_between _ _ _ hlo0 hhi0
    have hswap_ne : s0.swap ≠ s0 := wls_swap_ne' s0 hne0
    have T : ∀ s ∈ P, wlsJv s t0 y =
        (if s = s0 then wulffSegDir s0 else 0) + (if s = s0.swap then -wulffSegDir s0 else 0) := by
      intro s hs
      by_cases e0 : s = s0
      · rw [e0]; simp [hJd, Ne.symm hswap_ne]
      by_cases e1 : s = s0.swap
      · rw [e1]; simp [wls_jv_swap, hJd, hswap_ne]
      · rw [if_neg e0, if_neg e1]
        by_contra hJ
        obtain ⟨ha, hb, hlo, hhi, -⟩ := wls_jv_ne s t0 y hJ (hy1 s hs) (hy2 s hs)
        rcases hV1 s0 hs0 s hs hv0 (ha.trans hb.symm) (ha0.trans ha.symm) y hlo0 hhi0 hlo hhi
          with h | h
        · exact e0 h
        · exact e1 h
    have hJP : (P.map fun s => wlsJv s t0 y).sum = wulffSegDir s0 * wulffSegNet P s0 := by
      rw [wls_sum_congr P _ _ T, wls_sum_add, wls_sum_ite_eq, wls_sum_ite_eq]
      unfold wulffSegNet; ring
    have hJD : ((wulffLevelChain P ℓ).map fun s => wlsJv s t0 y).sum =
        ((wulffLevelChain P ℓ).count s0 : ℤ) * wulffSegDir s0 +
          ((wulffLevelChain P ℓ).count s0.swap : ℤ) * -wulffSegDir s0 := by
      rw [wls_sum_congr _ _ _ (fun s hs => T s (hDP s hs)), wls_sum_add, wls_sum_ite_eq,
        wls_sum_ite_eq]
    have hR : wulffChainWinding P (t0, y) = wulffChainWinding P (wulffSegMid s0) := by
      rw [← ha0]; exact wls_vert_const P hP s0 hs0 hv0 y ⟨hlo0, hhi0⟩
    have hd : wulffSegDir s0 = 1 ∨ wulffSegDir s0 = -1 := wls_dir_vert s0 hv0 hne0
    have hsw : 0 < -wulffSegNet P s0 → s0.swap ∈ P := by
      intro h
      unfold wulffSegNet at h
      exact List.count_pos_iff.1 (by omega)
    rw [hJP] at hP0
    rw [hJD, wls_count_nodup _ (wls_level_nodup P ℓ), wls_count_nodup _ (wls_level_nodup P ℓ)]
    simp only [wls_level_mem, wls_mid_swap, wls_dir_swap, wls_net_swap, hs0, true_and]
    rw [hR] at hP0 ⊢
    generalize wulffSegNet P s0 = n at *
    generalize wulffChainWinding P (wulffSegMid s0) = A at *
    generalize (P.map fun s => wlsCrossL s t0 y).sum = L at *
    generalize wulffSegDir s0 = d at *
    by_cases hn : 0 < -n
    · simp only [hsw hn, true_and]
      rcases hd with hd | hd <;> subst hd <;> split_ifs <;> omega
    · have : ¬ (s0.swap ∈ P ∧ 0 < -n ∧ min A (A + -d * -n) < ℓ ∧ ℓ ≤ max A (A + -d * -n)) :=
        fun h => hn h.2.1
      rw [if_neg this]
      rcases hd with hd | hd <;> subst hd <;> split_ifs <;> omega
  · simp only [not_exists, not_and, not_not] at hex
    have hJP : (P.map fun s => wlsJv s t0 y).sum = 0 := wls_sum_zero P _ hex
    have hJD : ((wulffLevelChain P ℓ).map fun s => wlsJv s t0 y).sum = 0 :=
      wls_sum_zero _ _ fun s hs => hex s (hDP s hs)
    rw [hJP] at hP0
    rw [hJD]
    have : (P.map fun s => wlsCrossL s t0 y).sum = wulffChainWinding P (t0, y) := by linarith
    rw [this]; ring

/-! ### Each piece is used at most once (`wulff_level_chains_subperm`) -/

theorem wls_dir_bound (s : (ℝ × ℝ) × (ℝ × ℝ)) : -1 ≤ wulffSegDir s ∧ wulffSegDir s ≤ 1 := by
  unfold wulffSegDir
  split_ifs <;> norm_num

theorem wls_range_sum (a b : ℤ) : ∀ N : ℕ,
    ((List.range N).map fun j : ℕ => (if a < (j : ℤ) + 1 ∧ (j : ℤ) + 1 ≤ b then (1 : ℤ) else 0) +
      (if a < -(j : ℤ) ∧ -(j : ℤ) ≤ b then 1 else 0)).sum =
      max 0 (min b N - max a 0) + max 0 (min b 0 - max a (-(N : ℤ)))
  | 0 => by
    simp only [List.range_zero, List.map_nil, List.sum_nil, Nat.cast_zero, neg_zero]
    omega
  | N + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, wls_range_sum a b N]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    push_cast
    split_ifs <;> omega

/-- **The level chains use each piece of `P` at most once (`wulff_level_chains_subperm`).** The levels `1, …, N` and
`0, −1, …, −(N − 1)` together form a sub-multiset of `P`. -/
theorem wulff_level_chains_subperm (P : List ((ℝ × ℝ) × (ℝ × ℝ))) (N : ℕ) :
    ((List.range N).flatMap fun j : ℕ =>
      wulffLevelChain P ((j : ℤ) + 1) ++ wulffLevelChain P (-(j : ℤ))).Subperm P := by
  classical
  rw [List.subperm_ext_iff]
  intro x _
  by_cases hc : x ∈ P ∧ 0 < wulffSegNet P x
  · set A := wulffChainWinding P (wulffSegMid x) with hA
    set n := wulffSegNet P x with hn
    set d := wulffSegDir x with hd
    have hc' : ∀ ℓ, (((wulffLevelChain P ℓ).count x : ℕ) : ℤ) =
        if min A (A + d * n) < ℓ ∧ ℓ ≤ max A (A + d * n) then 1 else 0 := by
      intro ℓ
      rw [wls_count_nodup _ (wls_level_nodup P ℓ)]
      simp only [wls_level_mem, hc, true_and, ← hA, ← hn, ← hd]
    have hsum : ∀ M : ℕ, ((((List.range M).flatMap fun j : ℕ =>
        wulffLevelChain P ((j : ℤ) + 1) ++ wulffLevelChain P (-(j : ℤ))).count x : ℕ) : ℤ) =
        ((List.range M).map fun j : ℕ =>
          (if min A (A + d * n) < (j : ℤ) + 1 ∧ (j : ℤ) + 1 ≤ max A (A + d * n) then (1 : ℤ)
            else 0) +
          (if min A (A + d * n) < -(j : ℤ) ∧ -(j : ℤ) ≤ max A (A + d * n) then 1 else 0)).sum := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [List.range_succ, List.flatMap_append, List.count_append, Nat.cast_add, ih,
          List.map_append, List.sum_append]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append,
          Nat.cast_add, hc', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hP : n ≤ (P.count x : ℤ) := by
      rw [hn]; unfold wulffSegNet; omega
    have hab : max A (A + d * n) - min A (A + d * n) ≤ n := by
      obtain ⟨h1, h2⟩ := wls_dir_bound x
      rw [← hd] at h1 h2
      have : d = -1 ∨ d = 0 ∨ d = 1 := by omega
      rcases this with h | h | h <;> rw [h] <;> omega
    have key := hsum N
    rw [wls_range_sum] at key
    have : ((((List.range N).flatMap fun j : ℕ =>
        wulffLevelChain P ((j : ℤ) + 1) ++ wulffLevelChain P (-(j : ℤ))).count x : ℕ) : ℤ) ≤
        (P.count x : ℤ) := by omega
    exact_mod_cast this
  · have : ((List.range N).flatMap fun j : ℕ =>
        wulffLevelChain P ((j : ℤ) + 1) ++ wulffLevelChain P (-(j : ℤ))).count x = 0 := by
      apply List.count_eq_zero_of_not_mem
      intro hx
      obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hx
      rcases List.mem_append.1 hj with h | h
      · exact hc ⟨((wls_level_mem P _ x).1 h).1, ((wls_level_mem P _ x).1 h).2.1⟩
      · exact hc ⟨((wls_level_mem P _ x).1 h).1, ((wls_level_mem P _ x).1 h).2.1⟩
    rw [this]; exact Nat.zero_le _

/-! ### A strip refinement of every chain (`wulff_strip_refinement_exists`) -/

/-- Slope and intercept of the line through a non-vertical segment, and the abscissa where the
lines of two segments meet (an arbitrary value if they are parallel). -/
noncomputable def wlsSlope (e : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := (e.2.2 - e.1.2) / (e.2.1 - e.1.1)

noncomputable def wlsIcpt (e : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := e.1.2 - wlsSlope e * e.1.1

noncomputable def wlsCrossX (e e' : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  (wlsIcpt e' - wlsIcpt e) / (wlsSlope e - wlsSlope e')

theorem wls_height_lin (e : (ℝ × ℝ) × (ℝ × ℝ)) (t : ℝ) (h : e.1.1 ≠ e.2.1) :
    wulffEdgeHeight e.1 e.2 t = wlsSlope e * t + wlsIcpt e := by
  unfold wulffEdgeHeight wlsIcpt wlsSlope
  have : e.2.1 - e.1.1 ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  field_simp
  ring

theorem wls_crossX_eq (e e' : (ℝ × ℝ) × (ℝ × ℝ)) (t : ℝ) (hk : wlsSlope e ≠ wlsSlope e')
    (h : wlsSlope e * t + wlsIcpt e = wlsSlope e' * t + wlsIcpt e') : t = wlsCrossX e e' := by
  unfold wlsCrossX
  rw [eq_div_iff (sub_ne_zero.2 hk)]
  linarith

theorem wls_orient (p q p' q' : ℝ) (h1 : min p q = min p' q') (h2 : max p q = max p' q') :
    (p' = p ∧ q' = q) ∨ (p' = q ∧ q' = p) := by
  rcases le_total p q with h | h <;> rcases le_total p' q' with h' | h'
  · rw [min_eq_left h, min_eq_left h'] at h1; rw [max_eq_right h, max_eq_right h'] at h2
    exact Or.inl ⟨h1.symm, h2.symm⟩
  · rw [min_eq_left h, min_eq_right h'] at h1; rw [max_eq_right h, max_eq_left h'] at h2
    exact Or.inr ⟨h2.symm, h1.symm⟩
  · rw [min_eq_right h, min_eq_left h'] at h1; rw [max_eq_left h, max_eq_right h'] at h2
    exact Or.inr ⟨h1.symm, h2.symm⟩
  · rw [min_eq_right h, min_eq_right h'] at h1; rw [max_eq_left h, max_eq_left h'] at h2
    exact Or.inl ⟨h2.symm, h1.symm⟩

/-- A chain is strip-refined if the abscissae `X` and heights `Y` of its end points have these
properties: crossings of the lines of the original segments are in `X`, non-vertical pieces lie
on the line of an original segment and contain no point of `X` inside their range, and vertical
pieces contain no point of `Y` inside their height range. -/
theorem wls_refined_of (Γ P : List ((ℝ × ℝ) × (ℝ × ℝ))) (X Y : List ℝ)
    (hcr : ∀ e ∈ Γ, ∀ e' ∈ Γ, wlsCrossX e e' ∈ X)
    (ha : ∀ s ∈ P, s.1.1 ∈ X ∧ s.2.1 ∈ X)
    (hb : ∀ s ∈ P, s.1.2 ∈ Y ∧ s.2.2 ∈ Y)
    (hc : ∀ s ∈ P, s.1.1 ≠ s.2.1 →
      (∀ x ∈ X, ¬ (min s.1.1 s.2.1 < x ∧ x < max s.1.1 s.2.1)) ∧
      ∃ e ∈ Γ, e.1.1 ≠ e.2.1 ∧ ∀ t, wulffEdgeHeight s.1 s.2 t = wulffEdgeHeight e.1 e.2 t)
    (hd : ∀ s ∈ P, s.1.1 = s.2.1 → ∀ y ∈ Y, ¬ (min s.1.2 s.2.2 < y ∧ y < max s.1.2 s.2.2)) :
    WulffStripRefined P := by
  refine ⟨X, ha, ?_, ?_, ?_, ?_⟩
  · intro s hs x hx
    by_cases hv : s.1.1 = s.2.1
    · rw [hv, min_self, max_self]; intro h; linarith [h.1, h.2]
    · exact (hc s hs hv).1 x hx
  · intro s hs s' hs' hne e1 e2
    have hne' : s'.1.1 ≠ s'.2.1 := by
      intro h; apply hne
      have : min s.1.1 s.2.1 = max s.1.1 s.2.1 := by rw [e1, e2, h, min_self, max_self]
      rcases le_total s.1.1 s.2.1 with h' | h'
      · rw [min_eq_left h', max_eq_right h'] at this; exact this
      · rw [min_eq_right h', max_eq_left h'] at this; exact this.symm
    obtain ⟨hX, e, he, hev, hlin⟩ := hc s hs hne
    obtain ⟨-, e', he', hev', hlin'⟩ := hc s' hs' hne'
    set k := wlsSlope e
    set c := wlsIcpt e
    set k' := wlsSlope e'
    set c' := wlsIcpt e'
    have L1 : ∀ t, wulffEdgeHeight s.1 s.2 t = k * t + c := fun t => by
      rw [hlin, wls_height_lin e t hev]
    have L2 : ∀ t, wulffEdgeHeight s'.1 s'.2 t = k' * t + c' := fun t => by
      rw [hlin', wls_height_lin e' t hev']
    set x1 := min s.1.1 s.2.1
    set x2 := max s.1.1 s.2.1
    have hx12 : x1 < x2 := min_lt_max.2 hne
    set m := (wulffSegMid s).1
    have hm : m = (x1 + x2) / 2 := wls_mid_fst s
    have hm' : (wulffSegMid s').1 = m := by rw [wls_mid_fst, hm, e1, e2]
    have g1 : (wulffSegMid s).2 = k * m + c := by rw [← wls_mid_height s hne, L1]
    have g2 : (wulffSegMid s').2 = k' * m + c' := by rw [← wls_mid_height s' hne', L2, hm']
    have hcross : k ≠ k' → ¬ (x1 < wlsCrossX e e' ∧ wlsCrossX e e' < x2) := fun _ =>
      hX _ (hcr e he e' he')
    have hmin : x1 < m ∧ m < x2 := by rw [hm]; constructor <;> linarith
    refine ⟨fun hg => ?_, fun hg t ht1 ht2 => ?_⟩
    · rw [g1, g2] at hg
      have hk : k = k' := by
        by_contra hk
        have := wls_crossX_eq e e' m hk hg
        exact hcross hk (this ▸ hmin)
      have hc' : c = c' := by rw [hk] at hg; linarith
      have hh : ∀ t, wulffEdgeHeight s'.1 s'.2 t = wulffEdgeHeight s.1 s.2 t := fun t => by
        rw [L1, L2, hk, hc']
      have p1 : s.1.2 = wulffEdgeHeight s.1 s.2 s.1.1 := (wwn_height_left _ _).symm
      have p2 : s.2.2 = wulffEdgeHeight s.1 s.2 s.2.1 := (wwn_height_right _ _ hne).symm
      have q1 : s'.1.2 = wulffEdgeHeight s.1 s.2 s'.1.1 := by
        rw [← hh]; exact (wwn_height_left _ _).symm
      have q2 : s'.2.2 = wulffEdgeHeight s.1 s.2 s'.2.1 := by
        rw [← hh]; exact (wwn_height_right _ _ hne').symm
      rcases wls_orient _ _ _ _ e1 e2 with ⟨o1, o2⟩ | ⟨o1, o2⟩
      · left
        refine Prod.ext (Prod.ext o1 ?_) (Prod.ext o2 ?_)
        · rw [q1, o1, ← p1]
        · rw [q2, o2, ← p2]
      · right
        refine Prod.ext (Prod.ext o1 ?_) (Prod.ext o2 ?_)
        · simp only [Prod.fst_swap]; rw [q1, o1, ← p2]
        · simp only [Prod.snd_swap]; rw [q2, o2, ← p1]
    · rw [g1, g2] at hg
      rw [L1, L2]
      by_cases hk : k = k'
      · rw [hk] at hg ⊢; linarith
      · set xs := wlsCrossX e e'
        have hkk : k - k' ≠ 0 := sub_ne_zero.2 hk
        have hxs' : (k - k') * xs = c' - c := by
          show (k - k') * ((c' - c) / (k - k')) = c' - c
          field_simp
        have hxs : k * xs + c = k' * xs + c' := by linear_combination hxs'
        have hD : ∀ τ, k' * τ + c' - (k * τ + c) = (k' - k) * (τ - xs) := fun τ => by
          linear_combination (-1 : ℝ) * hxs
        have hout := hcross hk
        have hside : 0 ≤ (t - xs) * (m - xs) := by
          by_cases h1 : xs ≤ x1
          · exact mul_nonneg (by linarith) (by linarith)
          · have : x2 ≤ xs := by
              by_contra h2; exact hout ⟨not_le.1 h1, not_le.1 h2⟩
            exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        have hDm : 0 < k' * m + c' - (k * m + c) := by
          rcases (show 0 ≤ k' * m + c' - (k * m + c) by linarith).lt_or_eq with h | h
          · exact h
          · exfalso
            have hm0 : m = xs := wls_crossX_eq e e' m hk (by linarith)
            exact hout (hm0 ▸ hmin)
        have hprod : 0 ≤ (k' * t + c' - (k * t + c)) * (k' * m + c' - (k * m + c)) := by
          rw [hD t, hD m]
          have : (k' - k) * (t - xs) * ((k' - k) * (m - xs)) = (k' - k) ^ 2 * ((t - xs) * (m - xs)) := by
            ring
          rw [this]
          exact mul_nonneg (sq_nonneg _) hside
        by_contra hlt
        have : k' * t + c' - (k * t + c) < 0 := by linarith
        have := mul_neg_of_neg_of_pos this hDm
        linarith
  · intro s hs s' hs' hv hv' hss y hy1 hy2 hy1' hy2'
    have hlo := wls_min_mem Y _ _ (hb s hs).1 (hb s hs).2
    have hhi := wls_max_mem Y _ _ (hb s hs).1 (hb s hs).2
    have hlo' := wls_min_mem Y _ _ (hb s' hs').1 (hb s' hs').2
    have hhi' := wls_max_mem Y _ _ (hb s' hs').1 (hb s' hs').2
    have d1 := hd s hs hv _ hlo'
    have d2 := hd s hs hv _ hhi'
    have d3 := hd s' hs' hv' _ hlo
    have d4 := hd s' hs' hv' _ hhi
    have e1 : min s.1.2 s.2.2 = min s'.1.2 s'.2.2 := by
      by_contra h
      rcases lt_or_gt_of_ne h with h | h
      · exact d1 ⟨h, by linarith⟩
      · exact d3 ⟨h, by linarith⟩
    have e2 : max s.1.2 s.2.2 = max s'.1.2 s'.2.2 := by
      by_contra h
      rcases lt_or_gt_of_ne h with h | h
      · exact d4 ⟨by linarith, h⟩
      · exact d2 ⟨by linarith, h⟩
    have a1 : s'.1.1 = s.1.1 := hss.symm
    have a2 : s'.2.1 = s.2.1 := by rw [← hv', ← hv, hss]
    have a3 : s'.1.1 = s.2.1 := by rw [a1, hv]
    have a4 : s'.2.1 = s.1.1 := by rw [a2, hv]
    rcases wls_orient _ _ _ _ e1 e2 with ⟨o1, o2⟩ | ⟨o1, o2⟩
    · left; exact Prod.ext (Prod.ext a1 o1) (Prod.ext a2 o2)
    · right; exact Prod.ext (Prod.ext a3 o1) (Prod.ext a4 o2)
  · intro s hs s' hs' hv e he _
    have hY : e.2 ∈ Y := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact (hb s' hs').1
      · exact (hb s' hs').2
    exact hd s hs hv _ hY

/-- Parameters `(z − lo)/d ∈ (0, 1)` of the points of `Z`, sorted increasingly without repetition. -/
noncomputable def wlsParams (Z : List ℝ) (lo d : ℝ) : List ℝ :=
  Finset.sort (((Z.map fun z => (z - lo) / d).toFinset.filter fun u => 0 < u ∧ u < 1))

theorem wls_params_mem (Z : List ℝ) (lo d u : ℝ) :
    u ∈ wlsParams Z lo d ↔ (∃ z ∈ Z, (z - lo) / d = u) ∧ 0 < u ∧ u < 1 := by
  unfold wlsParams
  simp only [Finset.mem_sort, Finset.mem_filter, List.mem_toFinset, List.mem_map]

theorem wls_params_lt (Z : List ℝ) (lo d : ℝ) : (wlsParams Z lo d).Pairwise (· < ·) := by
  unfold wlsParams
  exact ((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp fun h => lt_of_le_of_ne h.1 h.2

theorem wls_U_lt (Z : List ℝ) (lo d : ℝ) :
    (0 :: (wlsParams Z lo d ++ [1])).Pairwise (· < ·) := by
  rw [List.pairwise_cons, List.pairwise_append]
  refine ⟨fun u hu => ?_, ⟨wls_params_lt Z lo d, List.pairwise_singleton _ _, fun u hu v hv => ?_⟩⟩
  · rcases List.mem_append.1 hu with h | h
    · exact ((wls_params_mem Z lo d u).1 h).2.1
    · simp at h; rw [h]; norm_num
  · simp at hv; rw [hv]; exact ((wls_params_mem Z lo d u).1 hu).2.2

theorem wls_U_bounds (Z : List ℝ) (lo d : ℝ) :
    ∀ u ∈ 0 :: (wlsParams Z lo d ++ [1]), 0 ≤ u ∧ u ≤ 1 := by
  intro u hu
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | h | rfl
  · norm_num
  · have := (wls_params_mem Z lo d u).1 h; exact ⟨this.2.1.le, this.2.2.le⟩
  · norm_num

theorem wls_consec : ∀ (l : List ℝ), l.Pairwise (· < ·) → ∀ u u', (u, u') ∈ l.zip l.tail →
    u < u' ∧ ∀ z ∈ l, ¬ (u < z ∧ z < u')
  | [], _, u, u', h => by simp at h
  | [a], _, u, u', h => by simp at h
  | a :: b :: l, hl, u, u', h => by
    rw [List.tail_cons, List.zip_cons_cons, List.mem_cons] at h
    have hab : a < b := List.rel_of_pairwise_cons hl List.mem_cons_self
    rcases h with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨hab, fun z hz hz' => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact lt_irrefl _ hz'.1
      rcases List.mem_cons.1 hz with rfl | hz
      · exact lt_irrefl _ hz'.2
      · exact lt_asymm hz'.2 (List.rel_of_pairwise_cons (List.pairwise_cons.1 hl).2 hz)
    · have ih := wls_consec (b :: l) (List.pairwise_cons.1 hl).2 u u' h
      refine ⟨ih.1, fun z hz hz' => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · have hu : u ∈ b :: l := (List.of_mem_zip h).1
        rcases List.mem_cons.1 hu with rfl | hu
        · exact lt_asymm hz'.1 hab
        · exact lt_asymm hz'.1 (List.rel_of_pairwise_cons hl (List.mem_cons_of_mem _ hu))
      · exact ih.2 z hz hz'

theorem wls_mem_segSplit (a b : ℝ × ℝ) (ts : List ℝ) (s : (ℝ × ℝ) × (ℝ × ℝ))
    (hs : s ∈ wulffSegSplit a b ts) :
    ∃ u u', (u, u') ∈ (0 :: (ts ++ [1])).zip (0 :: (ts ++ [1])).tail ∧
      s = (a + u • (b - a), a + u' • (b - a)) := by
  rw [wlc_segSplit_eq] at hs
  unfold wulffPathChain at hs
  rw [show ((0 :: (ts ++ [1])).map fun t => a + t • (b - a)).tail =
    (ts ++ [1]).map fun t => a + t • (b - a) from rfl, List.zip_map] at hs
  obtain ⟨⟨u, u'⟩, hm, rfl⟩ := List.mem_map.1 hs
  exact ⟨u, u', hm, rfl⟩

theorem wls_mem_chainSplit (f : (ℝ × ℝ) × (ℝ × ℝ) → List ℝ) :
    ∀ (Γ : List ((ℝ × ℝ) × (ℝ × ℝ))) (s : (ℝ × ℝ) × (ℝ × ℝ)),
      s ∈ wulffChainSplit Γ (Γ.map f) → ∃ e ∈ Γ, s ∈ wulffSegSplit e.1 e.2 (f e)
  | [], s, h => by simp [wulffChainSplit] at h
  | e :: Γ, s, h => by
    simp only [List.map_cons, wulffChainSplit, List.mem_append] at h
    rcases h with h | h
    · exact ⟨e, List.mem_cons_self, h⟩
    · obtain ⟨e', he', h'⟩ := wls_mem_chainSplit f Γ s h
      exact ⟨e', List.mem_cons_of_mem _ he', h'⟩

theorem wls_param_between (c0 Δ u u' z : ℝ) (hΔ : Δ ≠ 0) (huu : u < u')
    (h : min (c0 + u * Δ) (c0 + u' * Δ) < z ∧ z < max (c0 + u * Δ) (c0 + u' * Δ)) :
    u < (z - c0) / Δ ∧ (z - c0) / Δ < u' := by
  set τ := (z - c0) / Δ with hτ
  have hz : z = c0 + τ * Δ := by rw [hτ]; field_simp; ring
  rw [hz] at h
  rcases lt_or_gt_of_ne hΔ with hn | hp
  · have : c0 + u' * Δ ≤ c0 + u * Δ := by nlinarith
    rw [min_eq_right this, max_eq_left this] at h
    obtain ⟨h1, h2⟩ := h
    constructor <;> nlinarith
  · have : c0 + u * Δ ≤ c0 + u' * Δ := by nlinarith
    rw [min_eq_left this, max_eq_right this] at h
    obtain ⟨h1, h2⟩ := h
    constructor <;> nlinarith

/-- Abscissae and heights used for the refinement. -/
noncomputable def wlsXs (Γ : List ((ℝ × ℝ) × (ℝ × ℝ))) : List ℝ :=
  Γ.map (fun e => e.1.1) ++ Γ.map (fun e => e.2.1) ++ Γ.flatMap fun e => Γ.map (wlsCrossX e)

noncomputable def wlsYs (Γ : List ((ℝ × ℝ) × (ℝ × ℝ))) : List ℝ :=
  Γ.map (fun e => e.1.2) ++ Γ.map (fun e => e.2.2) ++
    Γ.flatMap fun e => (wlsXs Γ).map (wulffEdgeHeight e.1 e.2)

noncomputable def wlsTs (Γ : List ((ℝ × ℝ) × (ℝ × ℝ))) (e : (ℝ × ℝ) × (ℝ × ℝ)) : List ℝ :=
  if e.1.1 = e.2.1 then wlsParams (wlsYs Γ) e.1.2 (e.2.2 - e.1.2)
  else wlsParams (wlsXs Γ) e.1.1 (e.2.1 - e.1.1)

theorem wls_Xs_fst (Γ : List ((ℝ × ℝ) × (ℝ × ℝ))) (e) (he : e ∈ Γ) : e.1.1 ∈ wlsXs Γ :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨e, he, rfl⟩))

theorem wls_Xs_snd (Γ : List ((ℝ × ℝ) × (ℝ × ℝ))) (e) (he : e ∈ Γ) : e.2.1 ∈ wlsXs Γ :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨e, he, rfl⟩))

theorem wls_Xs_cross (Γ : List ((ℝ × ℝ) × (ℝ × ℝ))) (e e') (he : e ∈ Γ) (he' : e' ∈ Γ) :
    wlsCrossX e e' ∈ wlsXs Γ :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨e, he, List.mem_map.2 ⟨e', he', rfl⟩⟩)

theorem wls_Ys_fst (Γ : List ((ℝ × ℝ) × (ℝ × ℝ))) (e) (he : e ∈ Γ) : e.1.2 ∈ wlsYs Γ :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨e, he, rfl⟩))

theorem wls_Ys_snd (Γ : List ((ℝ × ℝ) × (ℝ × ℝ))) (e) (he : e ∈ Γ) : e.2.2 ∈ wlsYs Γ :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨e, he, rfl⟩))

theorem wls_Ys_height (Γ : List ((ℝ × ℝ) × (ℝ × ℝ))) (e) (he : e ∈ Γ) (x : ℝ)
    (hx : x ∈ wlsXs Γ) : wulffEdgeHeight e.1 e.2 x ∈ wlsYs Γ :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨e, he, List.mem_map.2 ⟨x, hx, rfl⟩⟩)

theorem wls_pt_fst (a b : ℝ × ℝ) (u : ℝ) : (a + u • (b - a)).1 = a.1 + u * (b.1 - a.1) := by
  simp

theorem wls_pt_snd (a b : ℝ × ℝ) (u : ℝ) : (a + u • (b - a)).2 = a.2 + u * (b.2 - a.2) := by
  simp

/-- The facts about the pieces of the refinement used by `wls_refined_of`. -/
theorem wls_piece_facts (Γ : List ((ℝ × ℝ) × (ℝ × ℝ))) (s : (ℝ × ℝ) × (ℝ × ℝ))
    (hs : s ∈ wulffChainSplit Γ (Γ.map (wlsTs Γ))) :
    (s.1.1 ∈ wlsXs Γ ∧ s.2.1 ∈ wlsXs Γ) ∧ (s.1.2 ∈ wlsYs Γ ∧ s.2.2 ∈ wlsYs Γ) ∧
    (s.1.1 ≠ s.2.1 → (∀ x ∈ wlsXs Γ, ¬ (min s.1.1 s.2.1 < x ∧ x < max s.1.1 s.2.1)) ∧
      ∃ e ∈ Γ, e.1.1 ≠ e.2.1 ∧ ∀ t, wulffEdgeHeight s.1 s.2 t = wulffEdgeHeight e.1 e.2 t) ∧
    (s.1.1 = s.2.1 → ∀ y ∈ wlsYs Γ, ¬ (min s.1.2 s.2.2 < y ∧ y < max s.1.2 s.2.2)) := by
  obtain ⟨e, he, hse⟩ := wls_mem_chainSplit (wlsTs Γ) Γ s hs
  obtain ⟨u, u', hmem, rfl⟩ := wls_mem_segSplit _ _ _ _ hse
  have hu : u ∈ 0 :: (wlsTs Γ e ++ [1]) := (List.of_mem_zip hmem).1
  have hu' : u' ∈ 0 :: (wlsTs Γ e ++ [1]) := by
    have := (List.of_mem_zip hmem).2
    rw [List.tail_cons] at this
    exact List.mem_cons_of_mem _ this
  simp only [wls_pt_fst, wls_pt_snd]
  by_cases hv : e.1.1 = e.2.1
  · -- vertical parent
    have hts : wlsTs Γ e = wlsParams (wlsYs Γ) e.1.2 (e.2.2 - e.1.2) := by
      unfold wlsTs; rw [if_pos hv]
    rw [hts] at hu hu' hmem
    have hcon := wls_consec _ (wls_U_lt _ _ _) u u' hmem
    have hsub : e.2.1 - e.1.1 = 0 := by rw [hv]; ring
    have hY : ∀ w ∈ 0 :: (wlsParams (wlsYs Γ) e.1.2 (e.2.2 - e.1.2) ++ [1]),
        e.1.2 + w * (e.2.2 - e.1.2) ∈ wlsYs Γ := by
      intro w hw
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | h | rfl
      · simpa using wls_Ys_fst Γ e he
      · obtain ⟨⟨y, hy, hyw⟩, hw0, -⟩ := (wls_params_mem _ _ _ w).1 h
        have hd : e.2.2 - e.1.2 ≠ 0 := by
          intro hd; rw [hd, div_zero] at hyw; linarith
        rw [← hyw]; field_simp; ring_nf; exact hy
      · simpa using wls_Ys_snd Γ e he
    refine ⟨⟨by rw [hsub]; simpa using wls_Xs_fst Γ e he,
      by rw [hsub]; simpa using wls_Xs_fst Γ e he⟩, ⟨hY u hu, hY u' hu'⟩,
      fun h => absurd (by rw [hsub]; ring) h, fun _ y hy hyin => ?_⟩
    by_cases hd : e.2.2 - e.1.2 = 0
    · rw [hd, mul_zero, mul_zero, min_self, max_self] at hyin
      linarith [hyin.1, hyin.2]
    · have hb := wls_param_between e.1.2 (e.2.2 - e.1.2) u u' y hd hcon.1 hyin
      have hbd := wls_U_bounds _ _ _ u hu
      have hbd' := wls_U_bounds _ _ _ u' hu'
      apply hcon.2 _ _ hb
      refine List.mem_cons_of_mem _ (List.mem_append_left _ ((wls_params_mem _ _ _ _).2
        ⟨⟨y, hy, rfl⟩, by linarith [hb.1], by linarith [hb.2]⟩))
  · -- non-vertical parent
    have hts : wlsTs Γ e = wlsParams (wlsXs Γ) e.1.1 (e.2.1 - e.1.1) := by
      unfold wlsTs; rw [if_neg hv]
    rw [hts] at hu hu' hmem
    have hcon := wls_consec _ (wls_U_lt _ _ _) u u' hmem
    have hΔ : e.2.1 - e.1.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hv)
    have hX : ∀ w ∈ 0 :: (wlsParams (wlsXs Γ) e.1.1 (e.2.1 - e.1.1) ++ [1]),
        e.1.1 + w * (e.2.1 - e.1.1) ∈ wlsXs Γ ∧
          e.1.2 + w * (e.2.2 - e.1.2) ∈ wlsYs Γ := by
      intro w hw
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | h | rfl
      · constructor
        · simpa using wls_Xs_fst Γ e he
        · simpa using wls_Ys_fst Γ e he
      · obtain ⟨⟨x, hx, hxw⟩, -, -⟩ := (wls_params_mem _ _ _ w).1 h
        have h1 : e.1.1 + w * (e.2.1 - e.1.1) = x := by rw [← hxw]; field_simp; ring
        refine ⟨by rw [h1]; exact hx, ?_⟩
        have h2 : e.1.2 + w * (e.2.2 - e.1.2) = wulffEdgeHeight e.1 e.2 x := by
          unfold wulffEdgeHeight; rw [← hxw]
        rw [h2]; exact wls_Ys_height Γ e he x hx
      · constructor
        · simpa using wls_Xs_snd Γ e he
        · simpa using wls_Ys_snd Γ e he
    refine ⟨⟨(hX u hu).1, (hX u' hu').1⟩, ⟨(hX u hu).2, (hX u' hu').2⟩, fun _ => ⟨?_, ?_⟩,
      fun h => ?_⟩
    · intro x hx hxin
      have hb := wls_param_between e.1.1 (e.2.1 - e.1.1) u u' x hΔ hcon.1 hxin
      have hbd := wls_U_bounds _ _ _ u hu
      have hbd' := wls_U_bounds _ _ _ u' hu'
      apply hcon.2 _ _ hb
      refine List.mem_cons_of_mem _ (List.mem_append_left _ ((wls_params_mem _ _ _ _).2
        ⟨⟨x, hx, rfl⟩, by linarith [hb.1], by linarith [hb.2]⟩))
    · refine ⟨e, he, hv, fun t => ?_⟩
      have hne : u' - u ≠ 0 := sub_ne_zero.2 (ne_of_gt hcon.1)
      have h1 : (e.1.1 + u' * (e.2.1 - e.1.1)) - (e.1.1 + u * (e.2.1 - e.1.1)) =
          (u' - u) * (e.2.1 - e.1.1) := by ring
      have h2 : (e.1.2 + u' * (e.2.2 - e.1.2)) - (e.1.2 + u * (e.2.2 - e.1.2)) =
          (u' - u) * (e.2.2 - e.1.2) := by ring
      unfold wulffEdgeHeight
      simp only [wls_pt_fst, wls_pt_snd]
      rw [h1, h2]
      field_simp
      ring
    · exfalso
      have : (u' - u) * (e.2.1 - e.1.1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · linarith [hcon.1]
      · exact hΔ h'

theorem wls_split_perm : ∀ (Γ : List ((ℝ × ℝ) × (ℝ × ℝ))) (tss : List (List ℝ)),
    ((wulffChainSplit Γ tss).map Prod.fst ++ Γ.map Prod.snd).Perm
      ((wulffChainSplit Γ tss).map Prod.snd ++ Γ.map Prod.fst)
  | [], _ => by simp [wulffChainSplit]
  | s :: Γ, [] => by
    simp only [wulffChainSplit]
    exact List.perm_append_comm
  | s :: Γ, ts :: tss => by
    have ih := wls_split_perm Γ tss
    have hseg : ((wulffSegSplit s.1 s.2 ts).map Prod.fst ++ [s.2]).Perm
        (s.1 :: (wulffSegSplit s.1 s.2 ts).map Prod.snd) := by
      have := wlc_path_balanced_aux s.1 ((ts.map fun t => s.1 + t • (s.2 - s.1)) ++ [s.2])
      rw [show ((ts.map fun t => s.1 + t • (s.2 - s.1)) ++ [s.2]).getLastD s.1 = s.2 by simp]
        at this
      exact this
    simp only [wulffChainSplit, List.map_append, List.map_cons]
    rw [List.perm_iff_count] at ih hseg ⊢
    intro a
    have h1 := ih a
    have h2 := hseg a
    simp only [List.count_append, List.count_cons, List.count_nil] at h1 h2 ⊢
    omega

theorem wls_split_balanced (Γ : List ((ℝ × ℝ) × (ℝ × ℝ))) (tss : List (List ℝ))
    (hΓ : WulffChainBalanced Γ) : WulffChainBalanced (wulffChainSplit Γ tss) := by
  have h := wls_split_perm Γ tss
  unfold WulffChainBalanced at hΓ ⊢
  exact (List.perm_append_right_iff _).1 (h.trans (List.Perm.append_left _ hΓ))

/-- **Strip refinement (`wulff_strip_refinement_exists`).** Every chain of segments can be split at collinear points
(parameters `tss`, monotone in `[0, 1]`) into a strip-refined chain. -/
theorem wulff_strip_refinement_exists (Γ : List ((ℝ × ℝ) × (ℝ × ℝ))) :
    ∃ tss : List (List ℝ), (∀ ts ∈ tss, (0 :: (ts ++ [1])).Pairwise (· ≤ ·)) ∧
      WulffStripRefined (wulffChainSplit Γ tss) := by
  refine ⟨Γ.map (wlsTs Γ), fun ts hts => ?_, ?_⟩
  · obtain ⟨e, -, rfl⟩ := List.mem_map.1 hts
    unfold wlsTs
    split_ifs
    · exact (wls_U_lt _ _ _).imp le_of_lt
    · exact (wls_U_lt _ _ _).imp le_of_lt
  · exact wls_refined_of Γ _ (wlsXs Γ) (wlsYs Γ) (fun e he e' he' => wls_Xs_cross Γ e e' he he')
      (fun s hs => (wls_piece_facts Γ s hs).1) (fun s hs => (wls_piece_facts Γ s hs).2.1)
      (fun s hs => (wls_piece_facts Γ s hs).2.2.1) (fun s hs => (wls_piece_facts Γ s hs).2.2.2)

/-! ### The crystalline winding inequality, the hull floor and run-free hull stability -/

/-- Level chains for a closed facet walk: the data required by `wulff_walk_winding_sq_le_of_level_chains`, built from the strip
refinement (`wulff_strip_refinement_exists`) of its vertex path. -/
theorem wls_level_data (v : ℝ × ℝ) (L : List (ℝ × ℝ)) (hclosed : wulffWalkSum L = 0) :
    ∃ tss : List (List ℝ), (∀ ts ∈ tss, (0 :: (ts ++ [1])).Pairwise (· ≤ ·)) ∧
      ∃ ΓP ΓN : ℕ → List ((ℝ × ℝ) × (ℝ × ℝ)),
      (∀ j < L.length, WulffChainBalanced (ΓP j) ∧ WulffChainBalanced (ΓN j)) ∧
      (∀ j < L.length,
        (∀ᵐ p, wulffChainWinding (ΓP j) p =
          if (j : ℤ) + 1 ≤ wulffWinding (wulffWalkVerts v L) p then 1 else 0) ∧
        (∀ᵐ p, wulffChainWinding (ΓN j) p =
          if wulffWinding (wulffWalkVerts v L) p ≤ -((j : ℤ) + 1) then -1 else 0)) ∧
      ((List.range L.length).flatMap fun j => ΓP j ++ ΓN j).Subperm
        (wulffChainSplit (wulffPathChain (wulffWalkVerts v L)) tss) := by
  obtain ⟨tss, htss, href⟩ := wulff_strip_refinement_exists (wulffPathChain (wulffWalkVerts v L))
  have hw : ∀ p, wulffChainWinding (wulffChainSplit (wulffPathChain (wulffWalkVerts v L)) tss) p =
      wulffWinding (wulffWalkVerts v L) p := fun p =>
    (wulff_chain_split_eq (∅ : Set (ℝ × ℝ)) _ tss htss).1 p
  obtain ⟨rest, hv, hlast⟩ := wwn_walk_closed v L hclosed
  have hbal : WulffChainBalanced (wulffChainSplit (wulffPathChain (wulffWalkVerts v L)) tss) := by
    apply wls_split_balanced
    rw [hv]
    exact wulff_path_chain_balanced v rest hlast
  refine ⟨tss, htss,
    fun j => wulffLevelChain (wulffChainSplit (wulffPathChain (wulffWalkVerts v L)) tss) ((j : ℤ) + 1),
    fun j => wulffLevelChain (wulffChainSplit (wulffPathChain (wulffWalkVerts v L)) tss) (-(j : ℤ)),
    fun j _ => ⟨wulff_level_chain_balanced _ href hbal _, wulff_level_chain_balanced _ href hbal _⟩,
    fun j _ => ⟨ae_of_all _ fun p => ?_, ae_of_all _ fun p => ?_⟩,
    wulff_level_chains_subperm _ L.length⟩
  · rw [wulff_level_chain_winding _ href, hw]
    split_ifs <;> omega
  · rw [wulff_level_chain_winding _ href, hw]
    split_ifs <;> omega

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
  obtain ⟨tss, htss, ΓP, ΓN, hbal, hlev, hsub⟩ := wls_level_data v L hclosed
  exact wulff_walk_winding_sq_le_of_level_chains v T L hA hL hdir hlen hclosed hQ tss htss ΓP ΓN
    hbal hlev hsub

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
  obtain ⟨tss, htss, ΓP, ΓN, hbal, hlev, hsub⟩ := wls_level_data v L hclosed
  exact wulff_walk_hull_floor_of_level_chains v T L hA hL hdir hlen hclosed hQ tss htss ΓP ΓN
    hbal hlev hsub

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
  obtain ⟨C, hC, h⟩ := wulff_walk_hull_stable_of_winding_ineq φs hA M σ hσ
  refine ⟨C, hC, fun T hT hM hσT v v' L hL hdir hlen hcl hS hQ3 => h T hT hM hσT v v' L hL hdir hlen
    hcl hS hQ3 ?_⟩
  exact wulff_walk_winding_sq_le v T L (by rw [hT]; exact hA) hL hdir hlen hcl
    (lt_of_lt_of_le hσ hσT)

end Coelestis.Surface
