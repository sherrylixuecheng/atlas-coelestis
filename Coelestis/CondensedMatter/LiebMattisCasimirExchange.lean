import Coelestis.CondensedMatter.LiebMattisStrictSectorOrdering

/-!
# CD-22 · The ladder-form total-spin Casimir is the square of the total spin (spin one-half)

Theory: the total-spin Casimir used for the Lieb–Mattis theorem (Lieb and Mattis, 1962).
In the CD-68 convention the Casimir on the sector with `r` down spins is the ladder form
`S⁻S⁺ + S^z(S^z + 1)` (`liebMattisCasimir`). Here it is identified, as a matrix identity on
every sector, with the square of the total spin written as an exchange sum,
`(Σ_x S_x)² = Σ_{x ≠ y} S_x · S_y + Σ_x S_x²`, where `S_x · S_y` is the imported spin-half bond
exchange `spinHalfBond x y` (`P_xy / 2 - 1/4`, with `P_xy` the site transposition) and
`S_x² = 3/4` for spin one-half.

Setting: finite site set `V` with `N` sites; spin one-half; Ising configurations with `r`
down spins. No assumption on `r` (sectors with `r > N` are empty).

Proof sketch: compare matrix entries. On the diagonal, a transposition fixes a configuration
exactly when both sites have the same spin, giving `r(r-1) + (N-r)(N-r-1)` ordered pairs, and
`S⁻S⁺` has diagonal entry `r`. Off the diagonal, `t = P_xy s` holds for exactly the two ordered
pairs formed by the single site of `s \ t` and the single site of `t \ s`, when these
differences are single sites, and for none otherwise; `S⁻S⁺` has entry
`binom(|s ∩ t|, r - 1)`, which is one or zero in the same cases.

Not covered: spins higher than one half.

Catalogue id: CD-22. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false
open Matrix QM.ManyBody Finset Equiv
open scoped BigOperators

namespace Coelestis.CondensedMatter

section
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma mem_swap_smul'' (x y i : V) {r : ℕ} (s : SpinSector V r) :
    i ∈ (swap x y • s : SpinSector V r).val ↔ swap x y i ∈ s.val := by
  simpa only [Set.powersetCard.coe_smul, swap_inv, Perm.smul_def] using
    (mem_inv_smul_finset_iff (a := swap x y) (b := i) (s := s.val))

private lemma swap_smul_eq_self_iff {r : ℕ} (x y : V) (s : SpinSector V r) :
    swap x y • s = s ↔ (x ∈ s.val ↔ y ∈ s.val) := by
  constructor
  · intro h
    have hx := mem_swap_smul'' x y x s
    rw [h, swap_apply_left] at hx
    exact hx
  · intro h
    apply Subtype.ext
    ext i
    rw [mem_swap_smul'']
    by_cases hx : i = x
    · subst hx; rw [swap_apply_left]; exact h.symm
    by_cases hy : i = y
    · subst hy; rw [swap_apply_right]; exact h
    · rw [swap_apply_of_ne_of_ne hx hy]

private lemma eq_swap_of_diff {r : ℕ} (s t : SpinSector V r) (x y : V)
    (hx : s.val \ t.val = {x}) (hy : t.val \ s.val = {y}) : t = swap x y • s := by
  have hxs : x ∈ s.val ∧ x ∉ t.val := Finset.mem_sdiff.mp (by rw [hx]; exact mem_singleton_self x)
  have hyt : y ∈ t.val ∧ y ∉ s.val := Finset.mem_sdiff.mp (by rw [hy]; exact mem_singleton_self y)
  have hst : ∀ i, i ∈ s.val → i ∉ t.val → i = x := fun i h1 h2 =>
    mem_singleton.mp (by rw [← hx]; exact mem_sdiff.mpr ⟨h1, h2⟩)
  have hts : ∀ i, i ∈ t.val → i ∉ s.val → i = y := fun i h1 h2 =>
    mem_singleton.mp (by rw [← hy]; exact mem_sdiff.mpr ⟨h1, h2⟩)
  apply Subtype.ext
  ext i
  rw [mem_swap_smul'']
  by_cases hix : i = x
  · subst hix; rw [swap_apply_left]; exact ⟨fun h => absurd h hxs.2, fun h => absurd h hyt.2⟩
  by_cases hiy : i = y
  · subst hiy; rw [swap_apply_right]; exact ⟨fun _ => hxs.1, fun _ => hyt.1⟩
  rw [swap_apply_of_ne_of_ne hix hiy]
  constructor
  · intro hi
    by_contra hn
    exact hiy (hts i hi hn)
  · intro hi
    by_contra hn
    exact hix (hst i hi hn)

private lemma eq_swap_iff_diff {r : ℕ} (s t : SpinSector V r) (hst : s ≠ t) (x y : V) :
    t = swap x y • s ↔ (s.val \ t.val = {x} ∧ t.val \ s.val = {y}) ∨
      (s.val \ t.val = {y} ∧ t.val \ s.val = {x}) := by
  constructor
  · intro ht
    have mt : ∀ i, i ∈ t.val ↔ swap x y i ∈ s.val := fun i => by
      rw [ht]; exact mem_swap_smul'' x y i s
    have hne : ¬ (x ∈ s.val ↔ y ∈ s.val) := fun h =>
      hst (by rw [ht, (swap_smul_eq_self_iff x y s).mpr h])
    have hxy : x ≠ y := fun h => hne (by rw [h])
    have key : ∀ a b : V, a ≠ b → a ∈ s.val → b ∉ s.val →
        (∀ i, i ∈ t.val ↔ swap a b i ∈ s.val) →
        s.val \ t.val = {a} ∧ t.val \ s.val = {b} := by
      intro a b hab ha hb m
      have mta : a ∉ t.val := by rw [m, swap_apply_left]; exact hb
      have mtb : b ∈ t.val := by rw [m, swap_apply_right]; exact ha
      have mo : ∀ i, i ≠ a → i ≠ b → (i ∈ t.val ↔ i ∈ s.val) := fun i h1 h2 => by
        rw [m, swap_apply_of_ne_of_ne h1 h2]
      refine ⟨?_, ?_⟩ <;> ext i <;> simp only [mem_sdiff, mem_singleton]
      · constructor
        · rintro ⟨h1, h2⟩
          by_contra hia
          by_cases hib : i = b
          · exact hb (hib ▸ h1)
          · exact h2 ((mo i hia hib).mpr h1)
        · rintro rfl; exact ⟨ha, mta⟩
      · constructor
        · rintro ⟨h1, h2⟩
          by_contra hib
          by_cases hia : i = a
          · exact mta (hia ▸ h1)
          · exact h2 ((mo i hia hib).mp h1)
        · rintro rfl; exact ⟨mtb, hb⟩
    by_cases hx : x ∈ s.val
    · have hy : y ∉ s.val := fun h => hne ⟨fun _ => h, fun _ => hx⟩
      exact Or.inl (key x y hxy hx hy mt)
    · have hy : y ∈ s.val := by
        by_contra h; exact hne ⟨fun h' => absurd h' hx, fun h' => absurd h' h⟩
      refine Or.inr (key y x hxy.symm hy hx fun i => ?_)
      rw [mt, Equiv.swap_comm]
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact eq_swap_of_diff s t x y h1 h2
    · rw [Equiv.swap_comm]; exact eq_swap_of_diff s t y x h1 h2

/-- Diagonal pair count: transpositions fixing a configuration. -/
private lemma diag_count {r : ℕ} (s : SpinSector V r) :
    (∑ x : V, ∑ y ∈ (univ : Finset V).erase x, (if s = swap x y • s then (1 : ℝ) else 0)) =
      (r : ℝ) * (r - 1) + ((Fintype.card V : ℝ) - r) * ((Fintype.card V : ℝ) - r - 1) := by
  have hs : s.val.card = r := Set.powersetCard.mem_iff.mp s.2
  have hle : r ≤ Fintype.card V := hs ▸ card_le_univ _
  have hrow : ∀ x, (∑ y ∈ univ.erase x, (if s = swap x y • s then (1 : ℝ) else 0)) =
      if x ∈ s.val then (r : ℝ) - 1 else (Fintype.card V : ℝ) - r - 1 := by
    intro x
    simp_rw [eq_comm (a := s), swap_smul_eq_self_iff]
    rw [sum_boole, filter_erase]
    by_cases hx : x ∈ s.val
    · simp only [hx, true_iff, if_true]
      rw [filter_univ_mem, card_erase_of_mem hx, hs, Nat.cast_sub (by
        have := card_pos.mpr ⟨x, hx⟩; omega)]
      norm_num
    · simp only [hx, false_iff, if_false]
      have hf : univ.filter (fun y => y ∉ s.val) = s.valᶜ := by ext; simp
      rw [hf, card_erase_of_mem (mem_compl.mpr hx), card_compl, hs,
        Nat.cast_sub (by have := card_pos.mpr ⟨x, mem_compl.mpr hx⟩; rw [card_compl, hs] at this; omega),
        Nat.cast_sub hle]
      norm_num
  simp_rw [hrow]
  rw [sum_ite, sum_const, sum_const, filter_univ_mem, hs]
  have hf : univ.filter (fun x => x ∉ s.val) = s.valᶜ := by ext; simp
  rw [hf, card_compl, hs, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hle]

/-- Off-diagonal pair count. -/
private lemma offdiag_count {r : ℕ} (s t : SpinSector V r) (hst : s ≠ t) :
    (∑ x : V, ∑ y ∈ (univ : Finset V).erase x, (if t = swap x y • s then (1 : ℝ) else 0)) =
      if (s.val \ t.val).card = 1 then 2 else 0 := by
  simp_rw [eq_swap_iff_diff s t hst]
  split_ifs with h1
  · obtain ⟨a, ha⟩ := card_eq_one.mp h1
    have hs : s.val.card = r := Set.powersetCard.mem_iff.mp s.2
    have ht : t.val.card = r := Set.powersetCard.mem_iff.mp t.2
    have h2 : (t.val \ s.val).card = 1 := by
      have e1 := card_sdiff_add_card_inter s.val t.val
      have e2 := card_sdiff_add_card_inter t.val s.val
      rw [inter_comm] at e2
      omega
    obtain ⟨b, hb⟩ := card_eq_one.mp h2
    have hab : a ≠ b := by
      intro h
      have h1' : a ∈ s.val := (mem_sdiff.mp (by rw [ha]; exact mem_singleton_self a)).1
      have h2' : b ∉ s.val := (mem_sdiff.mp (by rw [hb]; exact mem_singleton_self b)).2
      exact h2' (h ▸ h1')
    simp only [ha, hb, singleton_inj]
    have hdiag : ∀ x, (if (a = x ∧ b = x) ∨ (a = x ∧ b = x) then (1 : ℝ) else 0) = 0 := by
      intro x
      rw [if_neg]
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact hab (h1.trans h2.symm)
    have hrow : ∀ x, (∑ y ∈ univ.erase x,
        (if (a = x ∧ b = y) ∨ (a = y ∧ b = x) then (1 : ℝ) else 0)) =
        ∑ y, (if a = x ∧ b = y then (1 : ℝ) else 0) +
          ∑ y, (if a = y ∧ b = x then (1 : ℝ) else 0) := by
      intro x
      rw [sum_erase _ (by
        rw [if_neg]
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact hab (h1.trans h2.symm)), ← sum_add_distrib]
      apply sum_congr rfl
      intro y _
      by_cases hP : a = x ∧ b = y
      · have hQ : ¬ (a = y ∧ b = x) := fun hQ => hab (hP.1.trans (hQ.2.symm))
        rw [if_pos (Or.inl hP), if_pos hP, if_neg hQ]; norm_num
      · by_cases hQ : a = y ∧ b = x
        · rw [if_pos (Or.inr hQ), if_neg hP, if_pos hQ]; norm_num
        · rw [if_neg (fun h => h.elim hP hQ), if_neg hP, if_neg hQ]; norm_num
    rw [Finset.sum_congr rfl (fun x _ => hrow x), sum_add_distrib]
    simp only [ite_and, sum_ite_irrel, sum_const_zero, sum_ite_eq, sum_ite_eq', mem_univ,
      if_true]
    norm_num
  · apply sum_eq_zero
    intro x _
    apply sum_eq_zero
    intro y _
    rw [if_neg]
    rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h1 (by rw [h, card_singleton])

private lemma spin_sector_filter_card' (n : ℕ) (P : Finset V → Prop) [DecidablePred P] :
    ((univ : Finset (SpinSector V n)).filter fun s => P s.val).card =
      ((univ : Finset V).powersetCard n |>.filter P).card := by
  apply Finset.card_bij (fun s _ => s.val)
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, s.property⟩, hs⟩
  · intro s _ t _ h
    exact Subtype.ext h
  · intro t ht
    obtain ⟨htc, htp⟩ := mem_filter.mp ht
    exact ⟨⟨t, (mem_powersetCard.mp htc).2⟩, mem_filter.mpr ⟨mem_univ _, htp⟩, rfl⟩

private lemma casimir_succ_entry (k : ℕ) (s t : SpinSector V (k + 1)) :
    liebMattisCasimir V (k + 1) s t =
      (((s.val ∩ t.val).card.choose k : ℕ) : ℝ) +
        liebMattisSz V (k + 1) * (liebMattisSz V (k + 1) + 1) * (if s = t then 1 else 0) := by
  have hset : ((univ : Finset V).powersetCard k).filter (· ⊆ s.val ∩ t.val) =
      (s.val ∩ t.val).powersetCard k := by
    ext u
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, and_comm]
  simp only [liebMattisCasimir]
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  congr 1
  simp only [transpose_apply, liebMattisRaise, ite_mul, one_mul, zero_mul,
    ← ite_and, ← subset_inter_iff, Finset.sum_boole]
  rw [spin_sector_filter_card' k (fun u : Finset V => u ⊆ s.val ∩ t.val), hset,
    card_powersetCard]

/-- **Ladder Casimir equals the squared total spin (spin one-half).** On every sector,
`S⁻S⁺ + S^z(S^z + 1) = Σ_{x ≠ y} S_x · S_y + (3/4) N`, the exchange-sum form of
`(Σ_x S_x)²` with `S_x² = 3/4`. -/
theorem lieb_mattis_casimir_exchange (r : ℕ) :
    liebMattisCasimir V r =
      ∑ x : V, ∑ y ∈ (univ : Finset V).erase x, spinHalfBond (r := r) x y +
        ((3 / 4 : ℝ) * Fintype.card V) • (1 : Matrix (SpinSector V r) (SpinSector V r) ℝ) := by
  ext s t
  have hb : ∀ x y, spinHalfBond (r := r) x y s t =
      (1 / 2 : ℝ) * (if t = swap x y • s then 1 else 0) - (if s = t then 1 / 4 else 0) := by
    intro x y
    simp only [spinHalfBond]
    split_ifs <;> norm_num
  have hconst : ∀ x : V, ∑ y ∈ univ.erase x, (if s = t then (1 / 4 : ℝ) else 0) =
      (if s = t then 1 / 4 else 0) * ((Fintype.card V : ℝ) - 1) := by
    intro x
    rw [sum_erase_eq_sub (mem_univ x), sum_const, card_univ, nsmul_eq_mul]
    ring
  have hrhs : (∑ x : V, ∑ y ∈ (univ : Finset V).erase x, spinHalfBond (r := r) x y +
      ((3 / 4 : ℝ) * Fintype.card V) • (1 : Matrix (SpinSector V r) (SpinSector V r) ℝ) :
        Matrix (SpinSector V r) (SpinSector V r) ℝ) s t =
      (1 / 2 : ℝ) * (∑ x : V, ∑ y ∈ (univ : Finset V).erase x, (if t = swap x y • s then (1 : ℝ) else 0)) -
        (if s = t then 1 / 4 else 0) * ((Fintype.card V : ℝ) * (Fintype.card V - 1)) +
        (3 / 4 * Fintype.card V) * (if s = t then 1 else 0) := by
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, hb, sum_sub_distrib, ← mul_sum, hconst, sum_const, card_univ, nsmul_eq_mul]
    ring
  rw [hrhs]
  have hs : s.val.card = r := Set.powersetCard.mem_iff.mp s.2
  have ht : t.val.card = r := Set.powersetCard.mem_iff.mp t.2
  by_cases hst : s = t
  · subst hst
    rw [if_pos rfl, if_pos rfl, diag_count]
    cases r with
    | zero =>
      simp only [liebMattisCasimir, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one, liebMattisSz]
      push_cast
      ring
    | succ k =>
      rw [casimir_succ_entry, if_pos rfl, inter_self, hs, Nat.choose_succ_self_right]
      simp only [liebMattisSz]
      push_cast
      ring
  · rw [if_neg hst, if_neg hst, offdiag_count s t hst]
    cases r with
    | zero =>
      exact absurd (Subtype.ext (by rw [card_eq_zero.mp hs, card_eq_zero.mp ht])) hst
    | succ k =>
      rw [casimir_succ_entry, if_neg hst, mul_zero, add_zero]
      have e1 := card_sdiff_add_card_inter s.val t.val
      rw [hs] at e1
      split_ifs with h1
      · rw [show (s.val ∩ t.val).card = k by omega, Nat.choose_self]
        norm_num
      · have h0 : (s.val \ t.val).card ≠ 0 := by
          intro h0
          apply hst
          apply Subtype.ext
          exact eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h0))
            (by rw [hs, ht])
        rw [Nat.choose_eq_zero_of_lt (by omega : (s.val ∩ t.val).card < k)]
        norm_num

end

end Coelestis.CondensedMatter
