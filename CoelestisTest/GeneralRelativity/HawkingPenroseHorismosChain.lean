import Coelestis.GeneralRelativity.HawkingPenroseHorismosChain

/-!
# GR-14 · Checks for the chained Hawking–Penrose components

Model on the ordered real line: one generator `γ (v, t) = t`, causal future `J = [0, ∞)`,
chronological future `I = (1, ∞)`, horismos `J \ I = [0, 1]`, and the exact Riccati expansion
`θ s = -1/(1 - s)` with unit constants. All hypotheses of the chained incompleteness theorem hold
together. Known answer: the derived compact horismos is `[0, 1]`. Without focusing (`I = ∅`)
all remaining compactness inputs hold but the horismos `[0, ∞)` is not compact, so the Riccati
input is not redundant.
-/

namespace Coelestis.GeneralRelativity.Test

open Set Filter Coelestis.GeneralRelativity

/-- The exact Riccati expansion is regular on every horismos window of the model. -/
private theorem model_expansion :
    ∀ v ∈ (univ : Set Unit), ∀ T : ℝ, 0 ≤ T →
      (∀ s ∈ Icc 0 T, (fun x : Unit × ℝ => x.2) (v, s) ∈ Ici (0 : ℝ) \ Ioi 1) →
      ∃ θ dθ : ℝ → ℝ, θ 0 ≤ -(fun _ : Unit => (1 : ℝ)) v ∧
        (∀ s ∈ Ico 0 T, HasDerivAt θ (dθ s) s) ∧
        (∀ s ∈ Ico 0 T, dθ s ≤ -(θ s) ^ 2 / (fun _ : Unit => (1 : ℝ)) v) := by
  intro v _ T hT hBoundary
  have hEnd : T ≤ 1 := le_of_not_gt (hBoundary T ⟨hT, le_rfl⟩).2
  refine ⟨fun s => -1 / (1 - s), fun s => -1 / (1 - s) ^ 2, by norm_num, ?_, ?_⟩
  · intro s hs
    have hDenom : 1 - s ≠ 0 := sub_ne_zero.mpr (ne_of_gt (hs.2.trans_le hEnd))
    convert (hasDerivAt_const s (-1 : ℝ)).div
      ((hasDerivAt_id' s).const_sub 1) hDenom using 1
    ring
  · intro s _
    apply le_of_eq
    rw [div_pow]
    ring

private theorem model_cover :
    ∀ x ∈ Ici (0 : ℝ) \ Ioi 1, ∃ v ∈ (univ : Set Unit), ∃ t : ℝ, 0 ≤ t ∧
      (fun x : Unit × ℝ => x.2) (v, t) = x :=
  fun x hx => ⟨(), mem_univ _, x, hx.1, rfl⟩

private theorem model_escape :
    ∀ L : Set ℝ, IsCompact L →
      ∀ᶠ n in atTop, (fun n : ℕ => -((n : ℝ) + 1)) n ∉ L ∧ (fun n : ℕ => (n : ℝ) + 2) n ∉ L := by
  intro L hL
  obtain ⟨lower, hLower⟩ := hL.bddBelow
  obtain ⟨upper, hUpper⟩ := hL.bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt (max (-lower) upper)
  refine eventually_atTop.2 ⟨N, fun n hn => ⟨fun hm => ?_, fun hm => ?_⟩⟩
  · have hCast : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    have := hLower hm
    have := (le_max_left (-lower) upper).trans_lt hN
    simp only at *
    linarith
  · have hCast : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    have := hUpper hm
    have := (le_max_right (-lower) upper).trans_lt hN
    simp only at *
    linarith

private theorem model_paths (n : ℕ) :
    Nonempty (Path ((fun n : ℕ => -((n : ℝ) + 1)) n) ((fun n : ℕ => (n : ℝ) + 2) n)) :=
  ⟨Path.ofLine (f := fun u : ℝ => -((n : ℝ) + 1) + u * (2 * (n : ℝ) + 3))
    (by fun_prop) (by simp) (by simp only; ring)⟩

/-- Known answer: in the model the derived compact horismos is `[0, 1]`. -/
example : IsCompact (Ici (0 : ℝ) \ Ioi 1) ∧ Ici (0 : ℝ) \ Ioi 1 = Icc 0 1 := by
  refine ⟨hawking_penrose_horismos_compact_of_riccati (N := Unit) (· ≤ ·) isOpen_Ioi isClosed_Ici
    isCompact_univ (fun x => x.2) continuous_snd (fun _ _ t ht => ht)
    (fun _ _ _ _ _ hst => hst) (fun p hp q hpq => mem_Ioi.mpr (lt_of_lt_of_le (mem_Ioi.mp hp) hpq))
    (fun _ => 1) (fun _ => 1) (fun _ _ => one_pos) (fun _ _ => one_pos)
    model_expansion model_cover, ?_⟩
  ext x
  simp

/-- Joint witness: every hypothesis of the chained incompleteness theorem holds in the model,
with initial data `ℝ × ℝ`, loss `|v|`, and completeness meaning nonzero velocity. -/
example : ∃ g ∈ {x : ℝ × ℝ | x.1 ∈ Ici (0 : ℝ) \ Ioi 1 ∧ (fun _ : ℝ => (1 : ℝ)) x.1 * ‖x.2‖ ^ 2 ≤ 1},
    (∀ j : ℕ, (fun (_ : ℕ) (x : ℝ × ℝ) => |x.2|) j g = 0) ∧ ¬ (fun x : ℝ × ℝ => x.2 ≠ 0) g :=
  hawking_penrose_incomplete_of_trapped_riccati (N := Unit) (· ≤ ·) (· < ·)
    isOpen_Ioi isClosed_Ici (fun _ hx => le_of_lt (lt_trans one_pos hx))
    isCompact_univ (fun x => x.2) continuous_snd (fun _ _ t ht => ht)
    (fun _ _ _ _ _ hst => hst) (fun p hp q hpq => mem_Ioi.mpr (lt_of_lt_of_le (mem_Ioi.mp hp) hpq))
    (fun _ => 1) (fun _ => 1) (fun _ _ => one_pos) (fun _ _ => one_pos)
    model_expansion model_cover
    (fun n : ℕ => -((n : ℝ) + 1)) (fun n : ℕ => (n : ℝ) + 2)
    (fun n => show -((n : ℝ) + 1) < (n : ℝ) + 2 by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    model_escape
    (fun n h => by simp only [mem_Ici] at h; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    (fun n => by simp only [mem_Ioi]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    model_paths
    (fun _ => 1) continuous_const 1 one_pos (fun _ _ => le_rfl)
    (fun _ x => |x.2|) (fun _ => continuous_snd.abs)
    (fun _ _ => ⟨((0 : ℝ), (0 : ℝ)), ⟨⟨mem_Ici.mpr le_rfl, by norm_num⟩, by norm_num⟩,
      fun _ _ => by simp⟩)
    (fun x : ℝ × ℝ => x.2 ≠ 0)
    (fun g _ hg => ⟨0, abs_pos.mpr hg⟩)

/-- Without focusing (`I = ∅`), generator continuity, causality, push-up and cover all hold, but
the horismos `[0, ∞)` is not compact: the entry derived from the Riccati input is essential. -/
example :
    (∀ x ∈ Ici (0 : ℝ) \ (∅ : Set ℝ), ∃ v ∈ (univ : Set Unit), ∃ t : ℝ, 0 ≤ t ∧
      (fun x : Unit × ℝ => x.2) (v, t) = x) ∧
    ¬ IsCompact (Ici (0 : ℝ) \ (∅ : Set ℝ)) := by
  refine ⟨fun x hx => ⟨(), mem_univ _, x, hx.1, rfl⟩, ?_⟩
  rw [sdiff_empty]
  intro hCompact
  obtain ⟨b, hb⟩ := hCompact.bddAbove
  have := hb (show b + 1 ∈ Ici (0 : ℝ) from ?_)
  · linarith
  · have := hb (show max b 0 ∈ Ici (0 : ℝ) from le_max_right b 0)
    simp only [mem_Ici]
    linarith [le_max_left b 0, le_max_right b 0]

end Coelestis.GeneralRelativity.Test
