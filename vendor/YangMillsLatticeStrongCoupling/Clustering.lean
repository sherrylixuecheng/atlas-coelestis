-- YangMillsTarget snapshot of `lattice/Clustering.lean` (working repository); text identical to the source except this line and the import lines.
import StrongCoupling
import Counting

/-! # Exponential clustering at strong coupling, from a count of lattice animals

`clustering_of_animals`: if the connected sets of plaquettes of size `n` through a given plaquette number at
most `K₀ ^ n` (`AnimalBound (plaqGraph l) K₀` for every side `l`; plaquettes adjacent when they share a link),
then `StrongCouplingClustering` holds, with `β₀ = 1 / (16 K₁)`, `c = 8 K₁`, `K = 24`, `K₁ = max |K₀| 1`:
constants that depend on nothing but the count. `plaqGraph_neighborSet_ncard_le`: every plaquette has at most
24 neighbours, so the count follows from a bound for graphs of bounded degree.

Proof (no cluster expansion, no convergence criterion; only that all activities are nonnegative for `β ≥ 0`):

1. Two independent copies `z = (U, U')` of the system: `2 Z² Cov(A, B) = ∫∫ w(U) w(U') (A(U) - A(U')) (B(U) - B(U'))`
   (`doubled_numerator`).
2. `w(U) w(U') = e^{-4β|P|} Σ_Q ∏_{p ∈ Q} σ_p(z)` with `σ_p = (1 + ρ_p(U)) (1 + ρ_p(U')) - 1 ∈ [0, e^{4β} - 1]`
   (`weight_mul_eq_sum`). So `2 Cov = Σ_Q T(Q) / Σ_Q W(Q)`, `W(Q) = ∫∫ σ^Q`, `T(Q) = ∫∫ σ^Q (A - A') (B - B')`.
3. `T(Q) = 0` unless `Q` contains a connected set of at least `d` plaquettes with a plaquette on `SA`
   (`term_eq_zero`, `term_eq_zero_of_no_linker`): otherwise exchange `U ↔ U'` on the links `L` of `SA` and of the
   plaquettes of `Q` attached to `SA` through `Q`. The product measure is invariant (`swapOn_preserving`), every
   `σ_p`, `p ∈ Q`, is invariant (its links are all in `L` or all outside), `B - B'` is invariant (`SB` is
   outside `L`, since a chain of fewer than `d` plaquettes cannot reach it: `walk_dist`), and `A - A'` is odd.
4. `|T(Q)| ≤ 4 a b W(Q)`, and `W(Q) ≤ (e^{4β} - 1)^{|Γ|} W(Q ∖ Γ)` for `Γ ⊆ Q` (pointwise). Hence
   `2 |Cov| ≤ 4 a b Σ_Γ (e^{4β} - 1)^{|Γ|}`, the sum over the connected `Γ` of step 3 (`covariance_bound`).
5. Counting (`linkers_sum_le`): a link lies on at most 6 plaquettes; geometric series from `|Γ| = d`. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Strong.ClusteringProof
open Function Filter Set MeasureTheory TopologicalSpace YangMills.Controls
open scoped Topology BigOperators Classical

/-! ## 1. Plaquettes: links, sites, the adjacency graph -/

/-- The four links of a plaquette. -/
def plaqLinks {l : ℕ+} (p : Plaq l) : Finset (Link l) :=
  {(p.1, p.2.val.1), (p.1 + Pi.single p.2.val.1 1, p.2.val.2),
    (p.1 + Pi.single p.2.val.2 1, p.2.val.1), (p.1, p.2.val.2)}

/-- The plaquette adjacency graph: distinct plaquettes are adjacent when they share a link. -/
def plaqGraph (l : ℕ+) : SimpleGraph (Plaq l) where
  Adj p q := p ≠ q ∧ ∃ e, e ∈ plaqLinks p ∧ e ∈ plaqLinks q
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.choose, h.2.choose_spec.2, h.2.choose_spec.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem plaqGraph_adj {l : ℕ+} {p q : Plaq l} :
    (plaqGraph l).Adj p q ↔ p ≠ q ∧ ∃ e, e ∈ plaqLinks p ∧ e ∈ plaqLinks q := Iff.rfl

/-- The activity of a plaquette depends only on its four links. -/
theorem activity_congr {g : GaugeGroup} {l : ℕ+} (β : ℝ) (U V : Configuration g l) (p : Plaq l)
    (h : ∀ e ∈ plaqLinks p, U e = V e) : activity β U p = activity β V p := by
  have h1 := h (p.1, p.2.val.1) (by simp [plaqLinks])
  have h2 := h (p.1 + Pi.single p.2.val.1 1, p.2.val.2) (by simp [plaqLinks])
  have h3 := h (p.1 + Pi.single p.2.val.2 1, p.2.val.1) (by simp [plaqLinks])
  have h4 := h (p.1, p.2.val.2) (by simp [plaqLinks])
  unfold activity plaqTrace plaquette
  rw [h1, h2, h3, h4]

/-- `s` is one of the four corners of the plaquette `p`. -/
def InPlaq {l : ℕ+} (p : Plaq l) (s : Site l) : Prop :=
  ∃ b₁ b₂ : Bool, s = p.1 + (if b₁ then Pi.single p.2.val.1 1 else 0) +
    (if b₂ then Pi.single p.2.val.2 1 else 0)

theorem inPlaq_of_link {l : ℕ+} {p : Plaq l} {e : Link l} (he : e ∈ plaqLinks p) :
    ∀ x ∈ linkSites e, InPlaq p x := by
  intro x hx
  simp only [plaqLinks, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;>
    simp only [linkSites, Finset.mem_insert, Finset.mem_singleton] at hx <;>
    rcases hx with rfl | rfl
  · exact ⟨false, false, by simp⟩
  · exact ⟨true, false, by simp⟩
  · exact ⟨true, false, by simp⟩
  · exact ⟨true, true, by simp⟩
  · exact ⟨false, true, by simp⟩
  · exact ⟨true, true, by simp [add_right_comm]⟩
  · exact ⟨false, false, by simp⟩
  · exact ⟨false, true, by simp⟩

theorem inPlaq_coord {l : ℕ+} {p : Plaq l} {s : Site l} (h : InPlaq p s) (a : Axis) :
    ∃ m : ℤ, (m = 0 ∨ m = 1) ∧ s a = p.1 a + (m : ZMod l.val) := by
  obtain ⟨b₁, b₂, rfl⟩ := h
  obtain ⟨x, ⟨⟨i, j⟩, hlt⟩⟩ := p
  have hij : i ≠ j := ne_of_lt hlt
  simp only [Pi.add_apply]
  by_cases h1 : a = i
  · have h2 : a ≠ j := fun h => hij (h1.symm.trans h)
    cases b₁
    · exact ⟨0, Or.inl rfl, by cases b₂ <;> simp [h2]⟩
    · exact ⟨1, Or.inr rfl, by cases b₂ <;> simp [h1, hij]⟩
  · by_cases h2 : a = j
    · cases b₂
      · exact ⟨0, Or.inl rfl, by cases b₁ <;> simp [h1]⟩
      · exact ⟨1, Or.inr rfl, by cases b₁ <;> simp [h2, hij.symm]⟩
    · exact ⟨0, Or.inl rfl, by cases b₁ <;> cases b₂ <;> simp [h1, h2]⟩

theorem valMinAbs_cast_le (n : ℕ) [NeZero n] (m : ℤ) :
    ((m : ZMod n)).valMinAbs.natAbs ≤ m.natAbs :=
  ZMod.natAbs_min_of_le_div_two n _ m (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)

/-- Two corners of a plaquette are at maximum-norm distance at most 1. -/
theorem siteDist_inPlaq {l : ℕ+} {p : Plaq l} {s t : Site l} (hs : InPlaq p s) (ht : InPlaq p t) :
    siteDist s t ≤ 1 := by
  unfold siteDist
  refine Finset.sup_le fun a _ => ?_
  obtain ⟨m, hm, hsa⟩ := inPlaq_coord hs a
  obtain ⟨m', hm', hta⟩ := inPlaq_coord ht a
  have h : s a - t a = ((m - m' : ℤ) : ZMod l.val) := by rw [hsa, hta]; push_cast; ring
  rw [h]
  refine (valMinAbs_cast_le _ _).trans ?_
  omega

theorem siteDist_triangle {l : ℕ+} (x y z : Site l) :
    siteDist x z ≤ siteDist x y + siteDist y z := by
  unfold siteDist
  refine Finset.sup_le fun a _ => ?_
  have h1 : x a - z a = (x a - y a) + (y a - z a) := by ring
  rw [h1]
  refine (ZMod.natAbs_valMinAbs_add_le _ _).trans ((Int.natAbs_add_le _ _).trans ?_)
  exact add_le_add
    (Finset.le_sup (f := fun a : Axis => (x a - y a).valMinAbs.natAbs) (Finset.mem_univ a))
    (Finset.le_sup (f := fun a : Axis => (y a - z a).valMinAbs.natAbs) (Finset.mem_univ a))

theorem adj_common_site {l : ℕ+} {p q : Plaq l} (h : (plaqGraph l).Adj p q) :
    ∃ u, InPlaq p u ∧ InPlaq q u := by
  obtain ⟨_, e, h1, h2⟩ := plaqGraph_adj.mp h
  exact ⟨e.1, inPlaq_of_link h1 _ (by simp [linkSites]), inPlaq_of_link h2 _ (by simp [linkSites])⟩

/-- A chain of `k + 1` plaquettes joins sites at maximum-norm distance at most `k + 1`. -/
theorem walk_dist {l : ℕ+} : ∀ {p q : Plaq l} (w : (plaqGraph l).Walk p q) (s t : Site l),
    InPlaq p s → InPlaq q t → siteDist s t ≤ w.length + 1 := by
  intro p q w
  induction w with
  | nil => intro s t hs ht; simpa using siteDist_inPlaq hs ht
  | cons hadj w ih =>
    intro s t hs ht
    obtain ⟨u, hu1, hu2⟩ := adj_common_site hadj
    calc siteDist s t ≤ siteDist s u + siteDist u t := siteDist_triangle _ _ _
      _ ≤ 1 + (w.length + 1) := add_le_add (siteDist_inPlaq hs hu1) (ih u t hu2 ht)
      _ = _ := by rw [SimpleGraph.Walk.length_cons]; ring

/-! ## 2. The degree of the plaquette graph -/

/-- The plaquettes on a link. -/
def linkPlaqs {l : ℕ+} (e : Link l) : Finset (Plaq l) := Finset.univ.filter fun p => e ∈ plaqLinks p

theorem card_dirs (a : Axis) :
    (Finset.univ.filter fun dir : Directions => dir.1.1 = a ∨ dir.1.2 = a).card = 3 := by
  revert a; decide

/-- A link lies on at most six plaquettes. -/
theorem card_linkPlaqs_le {l : ℕ+} (e : Link l) : (linkPlaqs e).card ≤ 6 := by
  have hsub : linkPlaqs e ⊆
      ((Finset.univ.filter fun dir : Directions => dir.1.1 = e.2 ∨ dir.1.2 = e.2) ×ˢ
        (Finset.univ : Finset Bool)).image (fun ds : Directions × Bool =>
          ((if ds.2 then e.1 else
            e.1 - Pi.single (if ds.1.1.1 = e.2 then ds.1.1.2 else ds.1.1.1) 1), ds.1)) := by
    intro p hp
    simp only [linkPlaqs, Finset.mem_filter, Finset.mem_univ, true_and, plaqLinks,
      Finset.mem_insert, Finset.mem_singleton] at hp
    rw [Finset.mem_image]
    obtain ⟨x, a⟩ := e
    obtain ⟨y, dir⟩ := p
    have hne : dir.1.1 ≠ dir.1.2 := ne_of_lt dir.2
    rcases hp with h | h | h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨(dir, true), by simp, by simp⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨(dir, false), by simp, by simp [hne]⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨(dir, false), by simp, by simp⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨(dir, true), by simp, by simp⟩
  calc (linkPlaqs e).card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ = 6 := by rw [Finset.card_product, card_dirs]; simp

/-- **Degree bound for the plaquette graph**: a plaquette has at most 24 neighbours (in fact 20). -/
theorem plaqGraph_neighborSet_ncard_le {l : ℕ+} (p : Plaq l) :
    ((plaqGraph l).neighborSet p).ncard ≤ 24 := by
  have hsub : (plaqGraph l).neighborSet p ⊆ ↑((plaqLinks p).biUnion linkPlaqs) := by
    intro q hq
    obtain ⟨_, e, h1, h2⟩ := plaqGraph_adj.mp hq
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨e, h1, by simp [linkPlaqs, h2]⟩
  calc ((plaqGraph l).neighborSet p).ncard
      ≤ (↑((plaqLinks p).biUnion linkPlaqs) : Set (Plaq l)).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = ((plaqLinks p).biUnion linkPlaqs).card := Set.ncard_coe_finset _
    _ ≤ ∑ e ∈ plaqLinks p, (linkPlaqs e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ plaqLinks p, 6 := Finset.sum_le_sum fun e _ => card_linkPlaqs_le e
    _ = (plaqLinks p).card * 6 := by simp
    _ ≤ 4 * 6 := Nat.mul_le_mul_right _ Finset.card_le_four

/-! ## 3. Linking sets of plaquettes -/

/-- The connected sets of at least `d` plaquettes with a plaquette on a link of `SA`. -/
def linkers {l : ℕ+} (SA : Finset (Link l)) (d : ℕ) : Finset (Finset (Plaq l)) :=
  Finset.univ.filter fun Γ => (∃ p ∈ Γ, ∃ e ∈ SA, e ∈ plaqLinks p) ∧ d ≤ Γ.card ∧
    ((plaqGraph l).induce (Γ : Set (Plaq l))).Connected

/-- A chain of plaquettes of `Q` from a link of `SA` to a link of `SB` contains a linking set. -/
theorem exists_linker {l : ℕ+} (Q : Finset (Plaq l)) (SA SB : Finset (Link l)) (d : ℕ)
    (hd : ∀ e ∈ SA, ∀ f ∈ SB, ∀ x ∈ linkSites e, ∀ y ∈ linkSites f, d ≤ siteDist x y)
    {q p : Plaq l} (w : (plaqGraph l).Walk q p) (hw : ∀ x ∈ w.support, x ∈ Q)
    {e : Link l} (he : e ∈ SA) (heq : e ∈ plaqLinks q) {f : Link l} (hf : f ∈ SB)
    (hfp : f ∈ plaqLinks p) : ∃ Γ ∈ linkers SA d, Γ ⊆ Q := by
  refine ⟨w.bypass.support.toFinset, ?_, ?_⟩
  · rw [linkers, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ⟨q, by simp, e, he, heq⟩, ?_, ?_⟩
    · rw [List.toFinset_card_of_nodup w.bypass_isPath.support_nodup,
        SimpleGraph.Walk.length_support]
      have h1 := hd e he f hf e.1 (by simp [linkSites]) f.1 (by simp [linkSites])
      exact h1.trans (walk_dist w.bypass _ _ (inPlaq_of_link heq _ (by simp [linkSites]))
        (inPlaq_of_link hfp _ (by simp [linkSites])))
    · have h := w.bypass.connected_induce_support
      have hs : ((w.bypass.support.toFinset : Finset (Plaq l)) : Set (Plaq l)) =
          {v | v ∈ w.bypass.support} := by ext v; simp
      rw [hs]; exact h
  · intro x hx
    exact hw x (w.support_bypass_subset_support (List.mem_toFinset.mp hx))

/-- The plaquettes of `Q` attached to `SA` through `Q`. -/
inductive Attached {l : ℕ+} (Q : Finset (Plaq l)) (SA : Finset (Link l)) : Plaq l → Prop
  | base (q : Plaq l) : q ∈ Q → (∃ e ∈ SA, e ∈ plaqLinks q) → Attached Q SA q
  | step (p p' : Plaq l) : Attached Q SA p → p' ∈ Q → (∃ e, e ∈ plaqLinks p ∧ e ∈ plaqLinks p') →
      Attached Q SA p'

theorem Attached.walk {l : ℕ+} {Q : Finset (Plaq l)} {SA : Finset (Link l)} {p : Plaq l}
    (h : Attached Q SA p) : ∃ q, (∃ e ∈ SA, e ∈ plaqLinks q) ∧
      ∃ w : (plaqGraph l).Walk q p, ∀ x ∈ w.support, x ∈ Q := by
  induction h with
  | base q hq he => exact ⟨q, he, SimpleGraph.Walk.nil, by simp [hq]⟩
  | step p p' _ hp' he ih =>
    obtain ⟨q, hq, w, hw⟩ := ih
    by_cases hpp : p = p'
    · subst hpp; exact ⟨q, hq, w, hw⟩
    · refine ⟨q, hq, w.concat (plaqGraph_adj.mpr ⟨hpp, he⟩), ?_⟩
      intro x hx
      rw [SimpleGraph.Walk.support_concat, List.mem_append,
        List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hw x hx
      · exact hp'

/-- The links exchanged between the two copies: those of `SA` and of the plaquettes attached to it. -/
def swapLinks {l : ℕ+} (Q : Finset (Plaq l)) (SA : Finset (Link l)) (e : Link l) : Prop :=
  e ∈ SA ∨ ∃ p, Attached Q SA p ∧ e ∈ plaqLinks p

theorem swapLinks_all_or_none {l : ℕ+} (Q : Finset (Plaq l)) (SA : Finset (Link l)) (p : Plaq l)
    (hp : p ∈ Q) : (∀ e ∈ plaqLinks p, swapLinks Q SA e) ∨ (∀ e ∈ plaqLinks p, ¬ swapLinks Q SA e) := by
  by_cases h : Attached Q SA p
  · exact Or.inl fun e he => Or.inr ⟨p, h, he⟩
  · refine Or.inr fun e he hL => ?_
    rcases hL with hSA | ⟨p', hp', he'⟩
    · exact h (.base p hp ⟨e, hSA, he⟩)
    · exact h (.step p' p hp' hp ⟨e, he', he⟩)

theorem swapLinks_not_SB {l : ℕ+} (Q : Finset (Plaq l)) (SA SB : Finset (Link l)) (d : ℕ)
    (hdisj : Disjoint SA SB)
    (hd : ∀ e ∈ SA, ∀ f ∈ SB, ∀ x ∈ linkSites e, ∀ y ∈ linkSites f, d ≤ siteDist x y)
    (hno : ∀ Γ ∈ linkers SA d, ¬ Γ ⊆ Q) : ∀ f ∈ SB, ¬ swapLinks Q SA f := by
  intro f hf hL
  rcases hL with hSA | ⟨p, hp, hfp⟩
  · exact Finset.disjoint_left.mp hdisj hSA hf
  · obtain ⟨q, ⟨e, he, heq⟩, w, hw⟩ := hp.walk
    obtain ⟨Γ, hΓ, hsub⟩ := exists_linker Q SA SB d hd w hw he heq hf hfp
    exact hno Γ hΓ hsub

/-! ## 4. Counting linking sets -/

theorem linkers_sum_le {l : ℕ+} (K₁ ε : ℝ)
    (hK : ∀ (v : Plaq l) (n : ℕ), ((animals (plaqGraph l) v n).card : ℝ) ≤ K₁ ^ n)
    (hK1 : 0 ≤ K₁) (hε : 0 ≤ ε) (hKε : K₁ * ε ≤ 1 / 2) (SA : Finset (Link l)) (d : ℕ) :
    ∑ Γ ∈ linkers SA d, ε ^ Γ.card ≤ 12 * SA.card * (K₁ * ε) ^ d := by
  have hx0 : 0 ≤ K₁ * ε := mul_nonneg hK1 hε
  have hC : ∀ p : Plaq l,
      ∑ Γ ∈ (linkers SA d).filter (fun Γ => p ∈ Γ), ε ^ Γ.card ≤ 2 * (K₁ * ε) ^ d := by
    intro p
    have hmaps : ∀ Γ ∈ (linkers SA d).filter (fun Γ => p ∈ Γ),
        Γ.card ∈ Finset.Ico d (Fintype.card (Plaq l) + 1) := by
      intro Γ hΓ
      rw [Finset.mem_Ico]
      have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hΓ).1).2.2.1
      exact ⟨h, Nat.lt_succ_of_le (Finset.card_le_univ Γ)⟩
    have hm : ∀ m : ℕ, ∑ Γ ∈ ((linkers SA d).filter (fun Γ => p ∈ Γ)).filter (fun Γ => Γ.card = m),
        ε ^ Γ.card ≤ (K₁ * ε) ^ m := by
      intro m
      calc ∑ Γ ∈ ((linkers SA d).filter (fun Γ => p ∈ Γ)).filter (fun Γ => Γ.card = m), ε ^ Γ.card
          = ∑ Γ ∈ ((linkers SA d).filter (fun Γ => p ∈ Γ)).filter (fun Γ => Γ.card = m), ε ^ m :=
            Finset.sum_congr rfl fun Γ hΓ => by rw [(Finset.mem_filter.mp hΓ).2]
        _ ≤ ∑ _Γ ∈ animals (plaqGraph l) p m, ε ^ m := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun Γ hΓ => ?_)
              (fun _ _ _ => pow_nonneg hε m)
            obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hΓ
            obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
            have h5 := (Finset.mem_filter.mp h3).2.2.2
            simp only [animals, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨h4, h2, h5⟩
        _ = (animals (plaqGraph l) p m).card * ε ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ K₁ ^ m * ε ^ m := mul_le_mul_of_nonneg_right (hK p m) (pow_nonneg hε m)
        _ = (K₁ * ε) ^ m := (mul_pow _ _ _).symm
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    calc ∑ m ∈ Finset.Ico d (Fintype.card (Plaq l) + 1),
          ∑ Γ ∈ ((linkers SA d).filter (fun Γ => p ∈ Γ)).filter (fun Γ => Γ.card = m), ε ^ Γ.card
        ≤ ∑ m ∈ Finset.Ico d (Fintype.card (Plaq l) + 1), (K₁ * ε) ^ m :=
          Finset.sum_le_sum fun m _ => hm m
      _ ≤ (K₁ * ε) ^ d / (1 - K₁ * ε) := geom_sum_Ico_le_of_lt_one hx0 (by linarith)
      _ ≤ 2 * (K₁ * ε) ^ d := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith [mul_nonneg (pow_nonneg hx0 d) (by linarith : (0:ℝ) ≤ 1 - 2 * (K₁ * ε))]
  have hA : ∀ Γ ∈ linkers SA d, ε ^ Γ.card ≤
      ∑ e ∈ SA, ∑ p ∈ linkPlaqs e, (if p ∈ Γ then ε ^ Γ.card else 0) := by
    intro Γ hΓ
    obtain ⟨p, hp, e, he, hep⟩ := (Finset.mem_filter.mp hΓ).2.1
    have h0 : ∀ p' : Plaq l, (0:ℝ) ≤ if p' ∈ Γ then ε ^ Γ.card else 0 := by
      intro p'; split_ifs
      · exact pow_nonneg hε _
      · exact le_rfl
    calc ε ^ Γ.card = (if p ∈ Γ then ε ^ Γ.card else 0) := by rw [if_pos hp]
      _ ≤ ∑ p' ∈ linkPlaqs e, (if p' ∈ Γ then ε ^ Γ.card else 0) :=
          Finset.single_le_sum (f := fun p' => if p' ∈ Γ then ε ^ Γ.card else 0)
            (fun p' _ => h0 p') (by simp [linkPlaqs, hep])
      _ ≤ _ := Finset.single_le_sum
          (f := fun e => ∑ p' ∈ linkPlaqs e, (if p' ∈ Γ then ε ^ Γ.card else 0))
          (fun e _ => Finset.sum_nonneg fun p' _ => h0 p') he
  calc ∑ Γ ∈ linkers SA d, ε ^ Γ.card
      ≤ ∑ Γ ∈ linkers SA d, ∑ e ∈ SA, ∑ p ∈ linkPlaqs e, (if p ∈ Γ then ε ^ Γ.card else 0) :=
        Finset.sum_le_sum hA
    _ = ∑ e ∈ SA, ∑ p ∈ linkPlaqs e, ∑ Γ ∈ linkers SA d, (if p ∈ Γ then ε ^ Γ.card else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ => Finset.sum_comm
    _ ≤ ∑ e ∈ SA, ∑ _p ∈ linkPlaqs e, 2 * (K₁ * ε) ^ d := by
        refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun p _ => ?_
        rw [← Finset.sum_filter]
        exact hC p
    _ = ∑ e ∈ SA, ((linkPlaqs e).card : ℝ) * (2 * (K₁ * ε) ^ d) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ _e ∈ SA, (6:ℝ) * (2 * (K₁ * ε) ^ d) :=
        Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right
          (by exact_mod_cast card_linkPlaqs_le e) (by positivity)
    _ = 12 * SA.card * (K₁ * ε) ^ d := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-! ## 5. Two copies of the system -/

/-- The product of two copies of the product measure. -/
abbrev prior2 (g : GaugeGroup) (l : ℕ+) (haar : Measure g.image) :
    Measure (Configuration g l × Configuration g l) :=
  (prior g l haar).prod (prior g l haar)

/-- The activity of a plaquette in the doubled system: `(1 + ρ_p(U)) (1 + ρ_p(U')) - 1`. -/
def sig {g : GaugeGroup} {l : ℕ+} (β : ℝ) (z : Configuration g l × Configuration g l)
    (p : Plaq l) : ℝ :=
  (1 + activity β z.1 p) * (1 + activity β z.2 p) - 1

theorem sig_nonneg {g : GaugeGroup} {l : ℕ+} {β : ℝ} (hβ : 0 ≤ β)
    (z : Configuration g l × Configuration g l) (p : Plaq l) : 0 ≤ sig β z p := by
  have h1 := activity_nonneg hβ z.1 p
  have h2 := activity_nonneg hβ z.2 p
  unfold sig
  nlinarith [mul_nonneg h1 h2]

theorem sig_le {g : GaugeGroup} {l : ℕ+} {β : ℝ} (hβ : 0 ≤ β)
    (z : Configuration g l × Configuration g l) (p : Plaq l) :
    sig β z p ≤ Real.exp (4 * β) - 1 := by
  have h1 := activity_nonneg hβ z.1 p
  have h2 := activity_nonneg hβ z.2 p
  have h3 := activity_le hβ z.1 p
  have h4 := activity_le hβ z.2 p
  have h5 : Real.exp (4 * β) = Real.exp (2 * β) * Real.exp (2 * β) := by
    rw [← Real.exp_add]; ring_nf
  have h6 : (1 + activity β z.1 p) * (1 + activity β z.2 p) ≤
      Real.exp (2 * β) * Real.exp (2 * β) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (Real.exp_pos _).le
  unfold sig
  rw [h5]
  linarith

theorem sig_measurable (g : GaugeGroup) (l : ℕ+) (β : ℝ) (p : Plaq l) :
    Measurable fun z : Configuration g l × Configuration g l => sig β z p :=
  ((((activity_measurable g l β p).comp measurable_fst).const_add 1).mul
    (((activity_measurable g l β p).comp measurable_snd).const_add 1)).sub_const 1

theorem sigProd_measurable (g : GaugeGroup) (l : ℕ+) (β : ℝ) (Q : Finset (Plaq l)) :
    Measurable fun z : Configuration g l × Configuration g l => ∏ p ∈ Q, sig β z p :=
  Finset.measurable_prod _ fun p _ => sig_measurable g l β p

theorem sigProd_nonneg {g : GaugeGroup} {l : ℕ+} {β : ℝ} (hβ : 0 ≤ β)
    (z : Configuration g l × Configuration g l) (Q : Finset (Plaq l)) : 0 ≤ ∏ p ∈ Q, sig β z p :=
  Finset.prod_nonneg fun p _ => sig_nonneg hβ z p

theorem sigProd_le {g : GaugeGroup} {l : ℕ+} {β : ℝ} (hβ : 0 ≤ β)
    (z : Configuration g l × Configuration g l) (Q : Finset (Plaq l)) :
    ∏ p ∈ Q, sig β z p ≤ (Real.exp (4 * β) - 1) ^ Q.card := by
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun p _ => sig_nonneg hβ z p) (fun p _ => sig_le hβ z p)

theorem sigProd_integrable (g : GaugeGroup) (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (haar : Measure g.image)
    [IsProbabilityMeasure haar] (Q : Finset (Plaq l)) :
    Integrable (fun z : Configuration g l × Configuration g l => ∏ p ∈ Q, sig β z p)
      (prior2 g l haar) := by
  refine Integrable.of_bound (sigProd_measurable g l β Q).aestronglyMeasurable
    ((Real.exp (4 * β) - 1) ^ Q.card) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sigProd_nonneg hβ z Q)]
  exact sigProd_le hβ z Q

/-- The weight of a set of plaquettes in the doubled system. -/
def weight2 (g : GaugeGroup) (l : ℕ+) (β : ℝ) (haar : Measure g.image) (Q : Finset (Plaq l)) : ℝ :=
  ∫ z, ∏ p ∈ Q, sig β z p ∂prior2 g l haar

theorem weight2_nonneg (g : GaugeGroup) (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (haar : Measure g.image)
    (Q : Finset (Plaq l)) : 0 ≤ weight2 g l β haar Q :=
  integral_nonneg fun z => sigProd_nonneg hβ z Q

/-- Removing a set `Γ` of plaquettes costs at most `(e^{4β} - 1)^{|Γ|}`. -/
theorem weight2_le_sdiff (g : GaugeGroup) (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (haar : Measure g.image)
    [IsProbabilityMeasure haar] (Q Γ : Finset (Plaq l)) (h : Γ ⊆ Q) :
    weight2 g l β haar Q ≤ (Real.exp (4 * β) - 1) ^ Γ.card * weight2 g l β haar (Q \ Γ) := by
  unfold weight2
  rw [← integral_const_mul]
  refine integral_mono (sigProd_integrable g l hβ haar Q)
    ((sigProd_integrable g l hβ haar (Q \ Γ)).const_mul _) fun z => ?_
  have h1 : ∏ p ∈ Q, sig β z p = (∏ p ∈ Γ, sig β z p) * ∏ p ∈ Q \ Γ, sig β z p :=
    (Finset.prod_sdiff h).symm.trans (mul_comm _ _)
  change ∏ p ∈ Q, sig β z p ≤ (Real.exp (4 * β) - 1) ^ Γ.card * ∏ p ∈ Q \ Γ, sig β z p
  rw [h1]
  exact mul_le_mul_of_nonneg_right (sigProd_le hβ z Γ) (sigProd_nonneg hβ z _)

/-- The expansion of the weight of the doubled system. -/
theorem weight_mul_eq_sum {g : GaugeGroup} {l : ℕ+} (β : ℝ)
    (z : Configuration g l × Configuration g l) :
    weight β z.1 * weight β z.2 = Real.exp (-(2 * β) * Fintype.card (Plaq l)) ^ 2 *
      ∑ Q : Finset (Plaq l), ∏ p ∈ Q, sig β z p := by
  have h : (∏ p : Plaq l, (1 + activity β z.1 p)) * ∏ p : Plaq l, (1 + activity β z.2 p) =
      ∏ p : Plaq l, (1 + sig β z p) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ => by unfold sig; ring
  rw [weight_eq_prod, weight_eq_prod, ← Finset.powerset_univ, ← Finset.prod_one_add, ← h]
  ring

/-- The sets of plaquettes containing a member of `𝒢` weigh at most `Σ_{Γ ∈ 𝒢} (e^{4β} - 1)^{|Γ|}` times
the full sum. -/
theorem bad_sum_le (g : GaugeGroup) (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (haar : Measure g.image)
    [IsProbabilityMeasure haar] (𝒢 : Finset (Finset (Plaq l))) :
    ∑ Q ∈ Finset.univ.filter (fun Q : Finset (Plaq l) => ∃ Γ ∈ 𝒢, Γ ⊆ Q), weight2 g l β haar Q ≤
      (∑ Γ ∈ 𝒢, (Real.exp (4 * β) - 1) ^ Γ.card) * ∑ Q : Finset (Plaq l), weight2 g l β haar Q := by
  have hW : ∀ Q : Finset (Plaq l), 0 ≤ weight2 g l β haar Q := weight2_nonneg g l hβ haar
  have hε : 0 ≤ Real.exp (4 * β) - 1 := by
    linarith [Real.one_le_exp (by positivity : (0:ℝ) ≤ 4 * β)]
  have h1 : ∀ Γ : Finset (Plaq l),
      ∑ Q ∈ Finset.univ.filter (fun Q : Finset (Plaq l) => Γ ⊆ Q), weight2 g l β haar Q ≤
        (Real.exp (4 * β) - 1) ^ Γ.card * ∑ Q : Finset (Plaq l), weight2 g l β haar Q := by
    intro Γ
    calc ∑ Q ∈ Finset.univ.filter (fun Q : Finset (Plaq l) => Γ ⊆ Q), weight2 g l β haar Q
        ≤ ∑ Q ∈ Finset.univ.filter (fun Q : Finset (Plaq l) => Γ ⊆ Q),
            (Real.exp (4 * β) - 1) ^ Γ.card * weight2 g l β haar (Q \ Γ) :=
          Finset.sum_le_sum fun Q hQ => weight2_le_sdiff g l hβ haar Q Γ (Finset.mem_filter.mp hQ).2
      _ = (Real.exp (4 * β) - 1) ^ Γ.card *
            ∑ Q ∈ Finset.univ.filter (fun Q : Finset (Plaq l) => Γ ⊆ Q),
              weight2 g l β haar (Q \ Γ) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hε _)
          rw [← Finset.sum_image (f := weight2 g l β haar) (g := fun Q : Finset (Plaq l) => Q \ Γ)
            (fun Q hQ Q' hQ' h => by
              have a := (Finset.mem_filter.mp hQ).2
              have b := (Finset.mem_filter.mp hQ').2
              have h' : Q \ Γ = Q' \ Γ := h
              rw [← Finset.sdiff_union_of_subset a, ← Finset.sdiff_union_of_subset b, h'])]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun Q _ _ => hW Q
  have h0 : ∀ (Q Γ : Finset (Plaq l)), 0 ≤ (if Γ ⊆ Q then weight2 g l β haar Q else 0) := by
    intro Q Γ; split_ifs
    · exact hW Q
    · exact le_rfl
  calc ∑ Q ∈ Finset.univ.filter (fun Q : Finset (Plaq l) => ∃ Γ ∈ 𝒢, Γ ⊆ Q), weight2 g l β haar Q
      ≤ ∑ Q ∈ Finset.univ.filter (fun Q : Finset (Plaq l) => ∃ Γ ∈ 𝒢, Γ ⊆ Q),
          ∑ Γ ∈ 𝒢, (if Γ ⊆ Q then weight2 g l β haar Q else 0) := by
        refine Finset.sum_le_sum fun Q hQ => ?_
        obtain ⟨Γ, hΓ, hsub⟩ := (Finset.mem_filter.mp hQ).2
        calc weight2 g l β haar Q = (if Γ ⊆ Q then weight2 g l β haar Q else 0) := by
              rw [if_pos hsub]
          _ ≤ _ := Finset.single_le_sum (f := fun Γ => if Γ ⊆ Q then weight2 g l β haar Q else 0)
              (fun Γ _ => h0 Q Γ) hΓ
    _ ≤ ∑ Q : Finset (Plaq l), ∑ Γ ∈ 𝒢, (if Γ ⊆ Q then weight2 g l β haar Q else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun Q _ _ => Finset.sum_nonneg fun Γ _ => h0 Q Γ
    _ = ∑ Γ ∈ 𝒢, ∑ Q : Finset (Plaq l), (if Γ ⊆ Q then weight2 g l β haar Q else 0) :=
        Finset.sum_comm
    _ = ∑ Γ ∈ 𝒢, ∑ Q ∈ Finset.univ.filter (fun Q : Finset (Plaq l) => Γ ⊆ Q),
          weight2 g l β haar Q := Finset.sum_congr rfl fun Γ _ => (Finset.sum_filter _ _).symm
    _ ≤ ∑ Γ ∈ 𝒢, (Real.exp (4 * β) - 1) ^ Γ.card * ∑ Q : Finset (Plaq l), weight2 g l β haar Q :=
        Finset.sum_le_sum fun Γ _ => h1 Γ
    _ = _ := (Finset.sum_mul _ _ _).symm

/-! ## 6. The exchange of the two copies on a set of links -/

/-- Exchange the two copies on the links of `L`. -/
def swapOn {g : GaugeGroup} {l : ℕ+} (L : Link l → Prop)
    (z : Configuration g l × Configuration g l) : Configuration g l × Configuration g l :=
  (fun e => if L e then z.2 e else z.1 e, fun e => if L e then z.1 e else z.2 e)

theorem swapOn_preserving (g : GaugeGroup) (l : ℕ+) (haar : Measure g.image)
    [IsProbabilityMeasure haar] (L : Link l → Prop) :
    MeasurePreserving (swapOn (g := g) L) (prior2 g l haar) (prior2 g l haar) := by
  let E := MeasurableEquiv.arrowProdEquivProdArrow g.image g.image (Link l)
  have hE : MeasurePreserving E (Measure.pi fun _ : Link l => haar.prod haar) (prior2 g l haar) :=
    measurePreserving_arrowProdEquivProdArrow g.image g.image (Link l) (fun _ => haar)
      (fun _ => haar)
  have hs : MeasurePreserving
      (fun (a : Link l → g.image × g.image) (e : Link l) =>
        (fun (e : Link l) (x : g.image × g.image) => if L e then Prod.swap x else x) e (a e))
      (Measure.pi fun _ : Link l => haar.prod haar) (Measure.pi fun _ : Link l => haar.prod haar) :=
    measurePreserving_pi (fun _ : Link l => haar.prod haar) (fun _ : Link l => haar.prod haar)
      (f := fun (e : Link l) (x : g.image × g.image) => if L e then Prod.swap x else x)
      (fun e => by
        by_cases h : L e
        · have hf : (fun x : g.image × g.image => if L e then Prod.swap x else x) = Prod.swap := by
            funext x; rw [if_pos h]
          rw [hf]; exact Measure.measurePreserving_swap
        · have hf : (fun x : g.image × g.image => if L e then Prod.swap x else x) = id := by
            funext x; rw [if_neg h]; rfl
          rw [hf]; exact MeasurePreserving.id _)
  have h := (hE.comp hs).comp (MeasurePreserving.symm E hE)
  have hfun : swapOn (g := g) L = (⇑E ∘ fun (a : Link l → g.image × g.image) (e : Link l) =>
      (fun (e : Link l) (x : g.image × g.image) => if L e then Prod.swap x else x) e (a e)) ∘
        ⇑E.symm := by
    funext z
    apply Prod.ext <;> funext e <;> by_cases h : L e <;>
      simp [swapOn, h, E, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
  rw [hfun]
  exact h

/-- **Vanishing of a term by the exchange symmetry.** If the links of `L` contain `SA`, miss `SB`, and
contain all or none of the links of each plaquette of `Q`, the term of `Q` vanishes. -/
theorem term_eq_zero (g : GaugeGroup) (l : ℕ+) (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] (Q : Finset (Plaq l)) (SA SB : Finset (Link l))
    (A B : Configuration g l → ℂ) (hAm : Measurable A) (hBm : Measurable B)
    (hA : DependsOn A (SA : Set (Link l))) (hB : DependsOn B (SB : Set (Link l)))
    (L : Link l → Prop)
    (hQ : ∀ p ∈ Q, (∀ e ∈ plaqLinks p, L e) ∨ (∀ e ∈ plaqLinks p, ¬ L e))
    (hSA : ∀ e ∈ SA, L e) (hSB : ∀ f ∈ SB, ¬ L f) :
    ∫ z, ((∏ p ∈ Q, sig β z p : ℝ) : ℂ) * ((A z.1 - A z.2) * (B z.1 - B z.2)) ∂prior2 g l haar = 0 := by
  set Φ : Configuration g l × Configuration g l → ℂ :=
    fun z => ((∏ p ∈ Q, sig β z p : ℝ) : ℂ) * ((A z.1 - A z.2) * (B z.1 - B z.2)) with hΦ
  have hΦm : Measurable Φ :=
    (Complex.measurable_ofReal.comp (sigProd_measurable g l β Q)).mul
      (((hAm.comp measurable_fst).sub (hAm.comp measurable_snd)).mul
        ((hBm.comp measurable_fst).sub (hBm.comp measurable_snd)))
  have hsig : ∀ z : Configuration g l × Configuration g l, ∀ p ∈ Q,
      sig β (swapOn L z) p = sig β z p := by
    intro z p hp
    rcases hQ p hp with h | h
    · have e1 : activity β (swapOn L z).1 p = activity β z.2 p :=
        activity_congr β _ _ p fun e he => by simp [swapOn, h e he]
      have e2 : activity β (swapOn L z).2 p = activity β z.1 p :=
        activity_congr β _ _ p fun e he => by simp [swapOn, h e he]
      unfold sig
      rw [e1, e2]; ring
    · have e1 : activity β (swapOn L z).1 p = activity β z.1 p :=
        activity_congr β _ _ p fun e he => by simp [swapOn, h e he]
      have e2 : activity β (swapOn L z).2 p = activity β z.2 p :=
        activity_congr β _ _ p fun e he => by simp [swapOn, h e he]
      unfold sig
      rw [e1, e2]
  have hodd : ∀ z, Φ (swapOn L z) = -Φ z := by
    intro z
    have a1 : A (swapOn L z).1 = A z.2 := hA fun e he => by
      simp [swapOn, hSA e (Finset.mem_coe.mp he)]
    have a2 : A (swapOn L z).2 = A z.1 := hA fun e he => by
      simp [swapOn, hSA e (Finset.mem_coe.mp he)]
    have b1 : B (swapOn L z).1 = B z.1 := hB fun e he => by
      simp [swapOn, hSB e (Finset.mem_coe.mp he)]
    have b2 : B (swapOn L z).2 = B z.2 := hB fun e he => by
      simp [swapOn, hSB e (Finset.mem_coe.mp he)]
    simp only [hΦ]
    rw [a1, a2, b1, b2, Finset.prod_congr rfl (hsig z)]
    ring
  have mp := swapOn_preserving g l haar L
  have h1 := integral_map (μ := prior2 g l haar) mp.measurable.aemeasurable (f := Φ) hΦm.aestronglyMeasurable
  rw [mp.map_eq] at h1
  simp only [hodd] at h1
  rw [integral_neg] at h1
  exact self_eq_neg.mp h1

theorem term_eq_zero_of_no_linker (g : GaugeGroup) (l : ℕ+) (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] (Q : Finset (Plaq l)) (SA SB : Finset (Link l))
    (A B : Configuration g l → ℂ) (hAm : Measurable A) (hBm : Measurable B)
    (hA : DependsOn A (SA : Set (Link l))) (hB : DependsOn B (SB : Set (Link l)))
    (d : ℕ) (hdisj : Disjoint SA SB)
    (hd : ∀ e ∈ SA, ∀ f ∈ SB, ∀ x ∈ linkSites e, ∀ y ∈ linkSites f, d ≤ siteDist x y)
    (hno : ∀ Γ ∈ linkers SA d, ¬ Γ ⊆ Q) :
    ∫ z, ((∏ p ∈ Q, sig β z p : ℝ) : ℂ) * ((A z.1 - A z.2) * (B z.1 - B z.2)) ∂prior2 g l haar = 0 :=
  term_eq_zero g l β haar Q SA SB A B hAm hBm hA hB (swapLinks Q SA)
    (swapLinks_all_or_none Q SA) (fun _ he => Or.inl he) (swapLinks_not_SB Q SA SB d hdisj hd hno)

/-! ## 7. The covariance as a ratio in the doubled system -/

theorem integral_four {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (fW fA fB fAB : α → ℂ) (iW : Integrable fW μ) (iA : Integrable fA μ) (iB : Integrable fB μ)
    (iAB : Integrable fAB μ) :
    ∫ z, (fAB z.1 * fW z.2 - fA z.1 * fB z.2 - fB z.1 * fA z.2 + fW z.1 * fAB z.2) ∂μ.prod μ =
      2 * ((∫ x, fW x ∂μ) * (∫ x, fAB x ∂μ) - (∫ x, fA x ∂μ) * ∫ x, fB x ∂μ) := by
  have i1 : Integrable (fun z : α × α => fAB z.1 * fW z.2 - fA z.1 * fB z.2) (μ.prod μ) :=
    (iAB.mul_prod iW).sub (iA.mul_prod iB)
  have i2 : Integrable (fun z : α × α => fAB z.1 * fW z.2 - fA z.1 * fB z.2 - fB z.1 * fA z.2)
      (μ.prod μ) := i1.sub (iB.mul_prod iA)
  rw [integral_add i2 (iW.mul_prod iAB), integral_sub i1 (iB.mul_prod iA),
    integral_sub (iAB.mul_prod iW) (iA.mul_prod iB),
    integral_prod_mul, integral_prod_mul, integral_prod_mul, integral_prod_mul]
  ring

theorem weight_mul_integrable (g : GaugeGroup) (l : ℕ+) (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] (F : Configuration g l → ℂ) (hF : Measurable F) (c : ℝ)
    (hc : ∀ U, ‖F U‖ ≤ c) : Integrable (fun U => (weight β U : ℂ) * F U) (prior g l haar) := by
  have h := (weight_integrable g l β haar).ofReal (𝕜 := ℂ)
  have h2 := h.bdd_mul (c := c) hF.aestronglyMeasurable (Eventually.of_forall hc)
  exact h2.congr (Eventually.of_forall fun U => mul_comm _ _)

/-- **Duplication of variables.** -/
theorem doubled_numerator (g : GaugeGroup) (l : ℕ+) (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] (A B : Configuration g l → ℂ) (hAm : Measurable A)
    (hBm : Measurable B) (a b : ℝ) (ha : ∀ U, ‖A U‖ ≤ a) (hb : ∀ U, ‖B U‖ ≤ b) :
    ∫ z, ((weight β z.1 * weight β z.2 : ℝ) : ℂ) * ((A z.1 - A z.2) * (B z.1 - B z.2))
        ∂prior2 g l haar =
      2 * (((partition g l β haar : ℝ) : ℂ) *
          (∫ U, (weight β U : ℂ) * (A U * B U) ∂prior g l haar) -
        (∫ U, (weight β U : ℂ) * A U ∂prior g l haar) *
          ∫ U, (weight β U : ℂ) * B U ∂prior g l haar) := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha 1)
  have iW : Integrable (fun U : Configuration g l => (weight β U : ℂ)) (prior g l haar) :=
    (weight_integrable g l β haar).ofReal
  have iA := weight_mul_integrable g l β haar A hAm a ha
  have iB := weight_mul_integrable g l β haar B hBm b hb
  have iAB := weight_mul_integrable g l β haar (fun U => A U * B U) (hAm.mul hBm) (a * b)
    (fun U => by rw [norm_mul]; exact mul_le_mul (ha U) (hb U) (norm_nonneg _) ha0)
  have h := integral_four (prior g l haar) _ _ _ _ iW iA iB iAB
  have hZ : ∫ U : Configuration g l, (weight β U : ℂ) ∂prior g l haar =
      ((partition g l β haar : ℝ) : ℂ) := by
    rw [integral_complex_ofReal]; rfl
  rw [hZ] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  push_cast
  ring

theorem cov_algebra (Z E2 S IAB IA IB T : ℂ) (hZ : Z ≠ 0) (hE : E2 ≠ 0) (hS : S ≠ 0)
    (hZZ : Z * Z = E2 * S) (h2 : E2 * T = 2 * (Z * IAB - IA * IB)) :
    Z⁻¹ * IAB - Z⁻¹ * IA * (Z⁻¹ * IB) = T / (2 * S) := by
  rw [eq_div_iff (mul_ne_zero two_ne_zero hS)]
  apply mul_left_cancel₀ hE
  have h3 : E2 * ((Z⁻¹ * IAB - Z⁻¹ * IA * (Z⁻¹ * IB)) * (2 * S)) =
      2 * (Z⁻¹ * IAB - Z⁻¹ * IA * (Z⁻¹ * IB)) * (Z * Z) := by rw [hZZ]; ring
  rw [h2, h3]
  field_simp

/-- **The covariance is bounded by the sum over linking sets.** -/
theorem covariance_bound (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar]
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (SA SB : Finset (Link l)) (A B : Configuration g l → ℂ)
    (hAm : Measurable A) (hBm : Measurable B)
    (hA : DependsOn A (SA : Set (Link l))) (hB : DependsOn B (SB : Set (Link l)))
    (a b : ℝ) (ha : ∀ U, ‖A U‖ ≤ a) (hb : ∀ U, ‖B U‖ ≤ b) (d : ℕ) (hdisj : Disjoint SA SB)
    (hd : ∀ e ∈ SA, ∀ f ∈ SB, ∀ x ∈ linkSites e, ∀ y ∈ linkSites f, d ≤ siteDist x y) :
    ‖∫ U, A U * B U ∂wilsonLaw g l β haar -
        (∫ U, A U ∂wilsonLaw g l β haar) * ∫ U, B U ∂wilsonLaw g l β haar‖ ≤
      2 * a * b * ∑ Γ ∈ linkers SA d, (Real.exp (4 * β) - 1) ^ Γ.card := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha 1)
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 1)
  let F : Configuration g l × Configuration g l → ℂ := fun z => (A z.1 - A z.2) * (B z.1 - B z.2)
  let T : Finset (Plaq l) → ℂ := fun Q => ∫ z, ((∏ p ∈ Q, sig β z p : ℝ) : ℂ) * F z ∂prior2 g l haar
  have hFm : Measurable F :=
    ((hAm.comp measurable_fst).sub (hAm.comp measurable_snd)).mul
      ((hBm.comp measurable_fst).sub (hBm.comp measurable_snd))
  have hFb : ∀ z, ‖F z‖ ≤ 4 * a * b := by
    intro z
    have h1 : ‖A z.1 - A z.2‖ ≤ 2 * a := (norm_sub_le _ _).trans (by linarith [ha z.1, ha z.2])
    have h2 : ‖B z.1 - B z.2‖ ≤ 2 * b := (norm_sub_le _ _).trans (by linarith [hb z.1, hb z.2])
    calc ‖F z‖ = ‖A z.1 - A z.2‖ * ‖B z.1 - B z.2‖ := norm_mul _ _
      _ ≤ (2 * a) * (2 * b) := mul_le_mul h1 h2 (norm_nonneg _) (by linarith)
      _ = 4 * a * b := by ring
  have hnormσ : ∀ (Q : Finset (Plaq l)) (z : Configuration g l × Configuration g l),
      ‖((∏ p ∈ Q, sig β z p : ℝ) : ℂ) * F z‖ ≤ 4 * a * b * ∏ p ∈ Q, sig β z p := by
    intro Q z
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sigProd_nonneg hβ z Q),
      mul_comm]
    exact mul_le_mul_of_nonneg_right (hFb z) (sigProd_nonneg hβ z Q)
  have hint : ∀ Q : Finset (Plaq l),
      Integrable (fun z => ((∏ p ∈ Q, sig β z p : ℝ) : ℂ) * F z) (prior2 g l haar) := fun Q =>
    Integrable.mono' ((sigProd_integrable g l hβ haar Q).const_mul (4 * a * b))
      ((Complex.measurable_ofReal.comp (sigProd_measurable g l β Q)).mul hFm).aestronglyMeasurable
      (Eventually.of_forall (hnormσ Q))
  have hZZ : partition g l β haar * partition g l β haar =
      Real.exp (-(2 * β) * Fintype.card (Plaq l)) ^ 2 * ∑ Q : Finset (Plaq l), weight2 g l β haar Q := by
    unfold partition weight2
    rw [← integral_prod_mul (μ := prior g l haar) (ν := prior g l haar)
      (fun U : Configuration g l => weight β U) (fun U : Configuration g l => weight β U)]
    simp only [weight_mul_eq_sum]
    rw [integral_const_mul, integral_finsetSum _ fun Q _ => sigProd_integrable g l hβ haar Q]
  have hS : 0 < ∑ Q : Finset (Plaq l), weight2 g l β haar Q := by
    have h := mul_pos (partition_pos g l β haar) (partition_pos g l β haar)
    rw [hZZ] at h
    exact (mul_pos_iff_of_pos_left (by positivity)).mp h
  have hnum : ∫ z, ((weight β z.1 * weight β z.2 : ℝ) : ℂ) * F z ∂prior2 g l haar =
      ((Real.exp (-(2 * β) * Fintype.card (Plaq l)) ^ 2 : ℝ) : ℂ) * ∑ Q : Finset (Plaq l), T Q := by
    have hw : ∀ z : Configuration g l × Configuration g l,
        ((weight β z.1 * weight β z.2 : ℝ) : ℂ) * F z =
          ((Real.exp (-(2 * β) * Fintype.card (Plaq l)) ^ 2 : ℝ) : ℂ) *
            ∑ Q : Finset (Plaq l), ((∏ p ∈ Q, sig β z p : ℝ) : ℂ) * F z := by
      intro z
      rw [weight_mul_eq_sum, ← Finset.sum_mul]
      push_cast
      ring
    simp only [hw]
    rw [integral_const_mul, integral_finsetSum _ fun Q _ => hint Q]
  have hcov : ∫ U, A U * B U ∂wilsonLaw g l β haar -
        (∫ U, A U ∂wilsonLaw g l β haar) * ∫ U, B U ∂wilsonLaw g l β haar =
      (∑ Q : Finset (Plaq l), T Q) /
        (2 * ((∑ Q : Finset (Plaq l), weight2 g l β haar Q : ℝ) : ℂ)) := by
    rw [integral_wilsonLaw, integral_wilsonLaw, integral_wilsonLaw]
    have h2 := doubled_numerator g l β haar A B hAm hBm a b ha hb
    rw [hnum] at h2
    refine cov_algebra _ _ _ _ _ _ _
      (Complex.ofReal_ne_zero.mpr (partition_pos g l β haar).ne')
      (Complex.ofReal_ne_zero.mpr (by positivity))
      (Complex.ofReal_ne_zero.mpr hS.ne') ?_ h2
    rw [← Complex.ofReal_mul, hZZ, Complex.ofReal_mul]
  have hT : ∀ Q : Finset (Plaq l), ‖T Q‖ ≤ 4 * a * b * weight2 g l β haar Q := by
    intro Q
    calc ‖T Q‖ ≤ ∫ z, 4 * a * b * ∏ p ∈ Q, sig β z p ∂prior2 g l haar :=
          norm_integral_le_of_norm_le ((sigProd_integrable g l hβ haar Q).const_mul _)
            (Eventually.of_forall (hnormσ Q))
      _ = _ := integral_const_mul _ _
  have hT0 : ∀ Q : Finset (Plaq l), (∀ Γ ∈ linkers SA d, ¬ Γ ⊆ Q) → T Q = 0 := fun Q hno =>
    term_eq_zero_of_no_linker g l β haar Q SA SB A B hAm hBm hA hB d hdisj hd hno
  have hsum : ‖∑ Q : Finset (Plaq l), T Q‖ ≤
      4 * a * b * ((∑ Γ ∈ linkers SA d, (Real.exp (4 * β) - 1) ^ Γ.card) *
        ∑ Q : Finset (Plaq l), weight2 g l β haar Q) := by
    calc ‖∑ Q : Finset (Plaq l), T Q‖ ≤ ∑ Q : Finset (Plaq l), ‖T Q‖ := norm_sum_le _ _
      _ = ∑ Q ∈ Finset.univ.filter (fun Q : Finset (Plaq l) => ∃ Γ ∈ linkers SA d, Γ ⊆ Q), ‖T Q‖ := by
          refine (Finset.sum_filter_of_ne fun Q _ hQ => ?_).symm
          by_contra hno
          push Not at hno
          exact hQ (by rw [hT0 Q hno, norm_zero])
      _ ≤ ∑ Q ∈ Finset.univ.filter (fun Q : Finset (Plaq l) => ∃ Γ ∈ linkers SA d, Γ ⊆ Q),
            4 * a * b * weight2 g l β haar Q := Finset.sum_le_sum fun Q _ => hT Q
      _ = 4 * a * b * ∑ Q ∈ Finset.univ.filter
            (fun Q : Finset (Plaq l) => ∃ Γ ∈ linkers SA d, Γ ⊆ Q), weight2 g l β haar Q :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (bad_sum_le g l hβ haar (linkers SA d)) (by positivity)
  have hn : ‖(2:ℂ) * ((∑ Q : Finset (Plaq l), weight2 g l β haar Q : ℝ) : ℂ)‖ =
      2 * ∑ Q : Finset (Plaq l), weight2 g l β haar Q := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hS]; simp
  rw [hcov, norm_div, hn, div_le_iff₀ (by positivity)]
  calc ‖∑ Q : Finset (Plaq l), T Q‖ ≤ _ := hsum
    _ = _ := by ring

/-! ## 8. Exponential clustering -/

/-- **Exponential clustering at strong coupling**, given the count of lattice animals in the plaquette
adjacency graph: `β₀ = 1 / (16 K₁)`, `c = 8 K₁`, `K = 24`, with `K₁ = max |K₀| 1`. -/
theorem clustering_of_animals (K₀ : ℝ) (hK : ∀ l : ℕ+, AnimalBound (plaqGraph l) K₀) :
    StrongCouplingClustering := by
  have hK1 : (1:ℝ) ≤ max |K₀| 1 := le_max_right _ _
  have hKb : ∀ (l : ℕ+) (v : Plaq l) (n : ℕ),
      ((animals (plaqGraph l) v n).card : ℝ) ≤ (max |K₀| 1) ^ n := by
    intro l v n
    refine (hK l v n).trans ((le_abs_self _).trans ?_)
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) n
  generalize max |K₀| 1 = K₁ at hK1 hKb
  refine ⟨1 / (16 * K₁), 8 * K₁, 24, by positivity, by positivity, by norm_num, ?_⟩
  intro g haar _ l β hβ0 hβ1 SA SB A B hAm hBm hA hB a b ha hb d hd
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha 1)
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 1)
  by_cases hcase : 1 ≤ d ∨ SA = ∅
  · have hdisj : Disjoint SA SB := by
      rcases hcase with h | h
      · rw [Finset.disjoint_left]
        intro e heA heB
        have h' := hd e heA e heB e.1 (by simp [linkSites]) e.1 (by simp [linkSites])
        rw [siteDist_self] at h'
        omega
      · rw [h]; exact Finset.disjoint_empty_left _
    have h16 : 16 * K₁ * β ≤ 1 := by
      have h := (le_div_iff₀ (by positivity)).mp hβ1
      linarith
    have hβ8 : 8 * β ≤ 1 / 2 := by nlinarith
    have hε0 : 0 ≤ Real.exp (4 * β) - 1 := by
      linarith [Real.one_le_exp (by positivity : (0:ℝ) ≤ 4 * β)]
    have hε : Real.exp (4 * β) - 1 ≤ 8 * β := by
      have h1 : Real.exp (4 * β) * (1 - 4 * β) ≤ 1 := by
        have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(4 * β)))
          (Real.exp_pos (4 * β)).le
        have h2 : Real.exp (4 * β) * Real.exp (-(4 * β)) = 1 := by rw [← Real.exp_add]; simp
        rw [h2] at h
        calc Real.exp (4 * β) * (1 - 4 * β) = Real.exp (4 * β) * (-(4 * β) + 1) := by ring
          _ ≤ 1 := h
      have h3 : (Real.exp (4 * β) - 1 - 8 * β) * (1 - 4 * β) ≤ 0 := by
        nlinarith [mul_nonneg hβ0 (by linarith : (0:ℝ) ≤ 1 - 8 * β)]
      linarith [nonpos_of_mul_nonpos_left h3 (by linarith : (0:ℝ) < 1 - 4 * β)]
    have hKε : K₁ * (Real.exp (4 * β) - 1) ≤ 1 / 2 := by nlinarith
    have h1 := covariance_bound g haar l hβ0 SA SB A B hAm hBm hA hB a b ha hb d hdisj hd
    have h2 := linkers_sum_le K₁ (Real.exp (4 * β) - 1) (hKb l) (by linarith) hε0 hKε SA d
    have h3 : (K₁ * (Real.exp (4 * β) - 1)) ^ d ≤ (8 * K₁ * β) ^ d :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) hε0) (by nlinarith) d
    calc _ ≤ 2 * a * b * ∑ Γ ∈ linkers SA d, (Real.exp (4 * β) - 1) ^ Γ.card := h1
      _ ≤ 2 * a * b * (12 * SA.card * (K₁ * (Real.exp (4 * β) - 1)) ^ d) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 2 * a * b * (12 * SA.card * (8 * K₁ * β) ^ d) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity)
      _ = 24 * SA.card * a * b * (8 * K₁ * β) ^ d := by ring
  · push Not at hcase
    obtain ⟨hd0, hne⟩ := hcase
    have hd0 : d = 0 := by omega
    subst hd0
    haveI := wilsonLaw_prob g l β haar
    have hcard : (1:ℝ) ≤ SA.card := by
      exact_mod_cast Finset.card_pos.mpr hne
    have i1 : ‖∫ U, A U * B U ∂wilsonLaw g l β haar‖ ≤ a * b := by
      have h := norm_integral_le_of_norm_le_const (μ := wilsonLaw g l β haar)
        (f := fun U => A U * B U) (C := a * b) (Eventually.of_forall fun U => by
          rw [norm_mul]; exact mul_le_mul (ha U) (hb U) (norm_nonneg _) ha0)
      simpa using h
    have i2 : ‖∫ U, A U ∂wilsonLaw g l β haar‖ ≤ a := by
      have h := norm_integral_le_of_norm_le_const (μ := wilsonLaw g l β haar)
        (f := A) (C := a) (Eventually.of_forall ha)
      simpa using h
    have i3 : ‖∫ U, B U ∂wilsonLaw g l β haar‖ ≤ b := by
      have h := norm_integral_le_of_norm_le_const (μ := wilsonLaw g l β haar)
        (f := B) (C := b) (Eventually.of_forall hb)
      simpa using h
    calc ‖∫ U, A U * B U ∂wilsonLaw g l β haar -
          (∫ U, A U ∂wilsonLaw g l β haar) * ∫ U, B U ∂wilsonLaw g l β haar‖
        ≤ ‖∫ U, A U * B U ∂wilsonLaw g l β haar‖ +
          ‖(∫ U, A U ∂wilsonLaw g l β haar) * ∫ U, B U ∂wilsonLaw g l β haar‖ := norm_sub_le _ _
      _ ≤ a * b + a * b := add_le_add i1 (by
          rw [norm_mul]; exact mul_le_mul i2 i3 (norm_nonneg _) ha0)
      _ ≤ 24 * SA.card * a * b * (8 * K₁ * β) ^ 0 := by
          rw [pow_zero, mul_one]
          nlinarith [mul_nonneg (mul_nonneg ha0 hb0) (by linarith : (0:ℝ) ≤ (SA.card : ℝ) - 1)]

end YangMills.Strong.ClusteringProof
