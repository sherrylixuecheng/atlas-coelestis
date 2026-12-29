import Coelestis.Surface.WulffWalkConvexPosition

/-!
# SF-09 · Polygons with equal per-direction edge lengths, and the literal hull form of the equality case

**Theory.** Planar crystalline Wulff construction, as in `Surface.WulffPolygonMinkowski`: a polygon is a
list `T` of entries `(φᵢ, xᵢ, yᵢ)` with admissible angles (`WulffPolyAngles`: strictly increasing,
consecutive gaps in `(0, π)`, total span in `(π, 2π)`) and its vertex list `wulffPolyVerts w T` is
`w, w + y₀d₀, w + y₀d₀ + y₁d₁, …` with `dᵢ = (cos φᵢ, sin φᵢ)`.

**Results.**
* `wulff_poly_hull_translate` (identification lemma): let `T₁`, `T₂` be admissible, `T₁` closed
  (`∑ y d = 0`), and suppose that for every direction `ψ` the total `y`-length of the entries of `T₁`
  with direction `d(ψ)` equals that of `T₂`. Then the vertex hulls are translates:
  `convexHull(vertices of T₁ from w₁) = c + convexHull(vertices of T₂ from w₂)` for some `c`.
  (The vertex *sets* are translates, `wulff_poly_verts_translate`.) The lists may differ by
  zero-length entries, by the choice of angle representatives modulo `2π` and by the cyclic starting
  point; no sign condition on the lengths and no closure of `T₂` is needed (closure of `T₂` follows).
* `wulff_walk_eq_hull_translate` (`wulff_walk_eq_hull_polygon`, literal form): a closed walk `L` with `ℓₖ ≥ 0`, edges in
  the admissible facet directions of `T`, per-direction lengths `xᵢ` and `S(L) = Q(x) > 0` has
  `convexHull(vertices of L) = c + convexHull(vertices of the x-polygon of T)`.
* `wulff_body_volume_energy_eq_translate` (`wulff_body_volume_energy_eq_hull`, literal form): in the equality case of the
  Lebesgue-area Wulff inequality for a compact Wulff shape `W` with `0 ∈ interior W` and a closed walk
  `L` of positive area, `W` is an admissible polygon, the per-direction lengths of `L` are `k yᵢ`
  (`k > 0`), and `convexHull(vertices of L) = c + k • W`.

**Assumptions.** As in `wulff_walk_eq_hull_polygon`/`wulff_body_volume_energy_eq_hull` (`Surface.WulffWalkConvexPosition`). The identification
lemma itself needs only admissible angle lists, closure of `T₁` and equal per-direction lengths.

**Not covered.** Curved competitors (non-polygonal `L`); dimension three.

**Proof sketch.** Admissible angles are strictly increasing with all differences `< 2π`, so the
directions in each list are pairwise distinct; hence equal per-direction totals mean that the entries
of nonzero length correspond one-to-one, with equal direction and length. Dropping zero-length
entries only removes duplicate vertices. Reduce angles to `r(φ) ∈ [0, 2π)`; an increasing list with
span `< 2π` splits as `A ++ B` with `B ++ A` strictly increasing in `r`. Two strictly `r`-sorted lists
of pairs `(r, y)` that are permutations of each other are equal, so the rotated lists have the same
edge vectors. Rotating a closed polygon to start at `w + ∑A` keeps its vertex set, and changing the
start point translates it. `wulff_walk_eq_hull_polygon`/`wulff_body_volume_energy_eq_hull` then combine the identification lemma with the polygon `T'`
of round 11 (`wulff_walk_eq_hull_polygon`, `wulff_body_volume_energy_eq_hull`): both `T'` and the
target polygon have, in every direction, the walk's total length (resp. `k` times the edge length of
`W`), and `convexHull (k • S) = k • convexHull S`.

Catalogue: SF-09 (numbering proposed after `wulff_body_volume_energy_eq_hull`).
-/

set_option autoImplicit false

open Real
open scoped Pointwise

namespace Coelestis.Surface

/-! ### Angles and directions -/

private theorem wid_dir_ne {a b : ℝ} (hab : a < b) (hba : b - a < 2 * π) :
    wulffPolyDir a ≠ wulffPolyDir b := by
  intro h
  have hc : cos a = cos b := congrArg Prod.fst h
  have hs : sin a = sin b := congrArg Prod.snd h
  have h1 : cos (b - a) = 1 := by
    rw [cos_sub, ← hc, ← hs]
    linear_combination sin_sq_add_cos_sq a
  have := (cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) hba).mp h1
  linarith

private theorem wid_bounds : ∀ (x : ℝ) (l : List ℝ), WulffPolyGaps (x :: l) →
    ∀ y ∈ x :: l, x ≤ y ∧ y ≤ wulffPolyLast x l
  | x, [], _, y, hy => by simp at hy; subst hy; exact ⟨le_rfl, le_rfl⟩
  | x, b :: l, h, y, hy => by
    have ih := wid_bounds b l h.2
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨le_rfl, h.1.1.le.trans (ih b (by simp)).2⟩
    · have := ih y hy; exact ⟨h.1.1.le.trans this.1, this.2⟩

private theorem wid_pairwise : ∀ (x : ℝ) (l : List ℝ), WulffPolyGaps (x :: l) →
    (x :: l).Pairwise (· < ·)
  | _, [], _ => List.pairwise_singleton _ _
  | _, b :: l, h =>
    List.Pairwise.cons (fun y hy => lt_of_lt_of_le h.1.1 (wid_bounds b l h.2 y hy).1)
      (wid_pairwise b l h.2)

/-- Admissible angles are strictly increasing and lie in a half-open window of length `2π`. -/
private theorem wid_angles (T : List (ℝ × ℝ × ℝ)) (hA : WulffPolyAngles (T.map Prod.fst)) :
    ∃ m : ℝ, (T.map Prod.fst).Pairwise (· < ·) ∧ ∀ t ∈ T, m ≤ t.1 ∧ t.1 < m + 2 * π := by
  rcases T with _ | ⟨t0, T⟩
  · simp [WulffPolyAngles] at hA
  · simp only [List.map_cons, WulffPolyAngles] at hA
    obtain ⟨hg, -, hspan⟩ := hA
    refine ⟨t0.1, ?_, fun t ht => ?_⟩
    · rw [List.map_cons]
      exact wid_pairwise _ _ hg
    · have hmem : t.1 ∈ (t0 :: T).map Prod.fst := List.mem_map.mpr ⟨t, ht, rfl⟩
      rw [List.map_cons] at hmem
      have := wid_bounds _ _ hg t.1 hmem
      exact ⟨this.1, by linarith [this.2]⟩

/-- Admissible angles give pairwise distinct directions. -/
private theorem wid_dirs (T : List (ℝ × ℝ × ℝ)) (hA : WulffPolyAngles (T.map Prod.fst)) :
    T.Pairwise (fun s t => wulffPolyDir s.1 ≠ wulffPolyDir t.1) := by
  obtain ⟨m, hP, hB⟩ := wid_angles T hA
  exact (List.pairwise_map.mp hP).imp_of_mem fun {s t} hs ht hst =>
    wid_dir_ne hst (by linarith [(hB s hs).1, (hB t ht).2])

/-- Angle reduced to `[0, 2π)`. -/
private noncomputable def widR (a : ℝ) : ℝ := toIcoMod two_pi_pos 0 a

private theorem wid_dir_r (a : ℝ) : wulffPolyDir (widR a) = wulffPolyDir a := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, a = widR a + n * (2 * π) :=
    ⟨toIcoDiv two_pi_pos 0 a, by rw [widR, ← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]⟩
  conv_rhs => rw [hn]
  simp only [wulffPolyDir, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

private theorem wid_r_mem (a : ℝ) : 0 ≤ widR a ∧ widR a < 2 * π := by
  have := toIcoMod_mem_Ico two_pi_pos 0 a
  rw [Set.mem_Ico, zero_add] at this
  exact this

private theorem wid_r_eq_of_dir {a b : ℝ} (h : wulffPolyDir a = wulffPolyDir b) :
    widR a = widR b := by
  have ha := wid_r_mem a
  have hb := wid_r_mem b
  rw [← wid_dir_r a, ← wid_dir_r b] at h
  rcases lt_trichotomy (widR a) (widR b) with hlt | heq | hgt
  · exact absurd h (wid_dir_ne hlt (by linarith))
  · exact heq
  · exact absurd h.symm (wid_dir_ne hgt (by linarith))

private theorem wid_r_val (a : ℝ) (n : ℤ) (h1 : (n : ℝ) * (2 * π) ≤ a)
    (h2 : a < (n : ℝ) * (2 * π) + 2 * π) : widR a = a - n * (2 * π) := by
  unfold widR
  rw [toIcoMod_eq_iff]
  refine ⟨⟨by linarith, by linarith⟩, n, ?_⟩
  rw [zsmul_eq_mul]
  ring

/-! ### Cyclic rotation to sorted reduced angles -/

private theorem wid_drop_ge (M : ℝ) : ∀ F : List (ℝ × ℝ × ℝ), (F.map Prod.fst).Pairwise (· < ·) →
    ∀ t ∈ F.dropWhile (fun s => decide (s.1 < M)), M ≤ t.1
  | [], _, t, ht => by simp at ht
  | s :: F, hP, t, ht => by
    rw [List.map_cons, List.pairwise_cons] at hP
    by_cases hs : s.1 < M
    · rw [List.dropWhile_cons_of_pos (by simpa using hs)] at ht
      exact wid_drop_ge M F hP.2 t ht
    · rw [List.dropWhile_cons_of_neg (by simpa using hs)] at ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact not_lt.mp hs
      · exact (not_lt.mp hs).trans (hP.1 t.1 (List.mem_map.mpr ⟨t, ht, rfl⟩)).le

/-- An increasing list with span `< 2π` is a cyclic rotation of a list sorted by reduced angle. -/
private theorem wid_rotate (F : List (ℝ × ℝ × ℝ)) (m : ℝ)
    (hP : (F.map Prod.fst).Pairwise (· < ·)) (hB : ∀ t ∈ F, m ≤ t.1 ∧ t.1 < m + 2 * π) :
    ∃ A B : List (ℝ × ℝ × ℝ), F = A ++ B ∧
      (B ++ A).Pairwise (fun s t => widR s.1 < widR t.1) := by
  obtain ⟨n, hm⟩ : ∃ n : ℤ, (n : ℝ) * (2 * π) ≤ m ∧ m < (n : ℝ) * (2 * π) + 2 * π := by
    refine ⟨toIcoDiv two_pi_pos 0 m, ?_⟩
    have h1 := toIcoMod_mem_Ico two_pi_pos 0 m
    have h2 : toIcoMod two_pi_pos 0 m + toIcoDiv two_pi_pos 0 m • (2 * π) = m := by
      rw [toIcoMod_add_toIcoDiv_zsmul]
    rw [zsmul_eq_mul] at h2
    rw [Set.mem_Ico, zero_add] at h1
    constructor <;> linarith [h1.1, h1.2]
  set p : ℝ × ℝ × ℝ → Bool := fun s => decide (s.1 < (n : ℝ) * (2 * π) + 2 * π) with hp
  refine ⟨F.takeWhile p, F.dropWhile p, List.takeWhile_append_dropWhile.symm, ?_⟩
  have hA : ∀ t ∈ F.takeWhile p, widR t.1 = t.1 - (n : ℝ) * (2 * π) ∧ m ≤ t.1 := by
    intro t ht
    have h1 : t.1 < (n : ℝ) * (2 * π) + 2 * π := by
      have := List.all_eq_true.mp (List.all_takeWhile (p := p) (l := F)) t ht
      simpa [hp] using this
    have h2 := hB t ((List.takeWhile_sublist p).subset ht)
    exact ⟨wid_r_val t.1 n (by linarith [h2.1, hm.1]) h1, h2.1⟩
  have hBv : ∀ t ∈ F.dropWhile p, widR t.1 = t.1 - ((n : ℝ) * (2 * π) + 2 * π) ∧ t.1 < m + 2 * π := by
    intro t ht
    have h1 := wid_drop_ge ((n : ℝ) * (2 * π) + 2 * π) F hP t ht
    have h2 := hB t ((List.dropWhile_sublist p).subset ht)
    refine ⟨?_, h2.2⟩
    have := wid_r_val t.1 (n + 1) (by push_cast; linarith) (by push_cast; linarith [hm.2, h2.2])
    rw [this]
    push_cast
    ring
  have hPF : F.Pairwise (fun s t => s.1 < t.1) := List.pairwise_map.mp hP
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · exact (hPF.sublist (List.dropWhile_sublist p)).imp_of_mem fun {s t} hs ht hst => by
      rw [(hBv s hs).1, (hBv t ht).1]
      linarith
  · exact (hPF.sublist (List.takeWhile_sublist p)).imp_of_mem fun {s t} hs ht hst => by
      rw [(hA s hs).1, (hA t ht).1]
      linarith
  · intro s hs t ht
    rw [(hBv s hs).1, (hA t ht).1]
    linarith [(hBv s hs).2, (hA t ht).2]

/-! ### Vertex lists -/

private theorem wid_head_mem : ∀ (T : List (ℝ × ℝ × ℝ)) (w : ℝ × ℝ), w ∈ wulffPolyVerts w T
  | [], w => by simp [wulffPolyVerts]
  | _ :: _, w => by simp [wulffPolyVerts]

private theorem wid_verts_append (u : ℝ × ℝ) : ∀ (A B : List (ℝ × ℝ × ℝ)) (w : ℝ × ℝ),
    u ∈ wulffPolyVerts w (A ++ B) ↔
      u ∈ wulffPolyVerts w A ∨ u ∈ wulffPolyVerts (w + wulffPolyYSum A) B
  | [], B, w => by
    simp only [List.nil_append, wulffPolyVerts, List.mem_singleton, ysum_nil, add_zero]
    constructor
    · exact Or.inr
    · rintro (rfl | h)
      exacts [wid_head_mem B _, h]
  | t :: A, B, w => by
    simp only [List.cons_append, wulffPolyVerts, List.mem_cons, ysum_cons, wid_verts_append u A B,
      add_assoc]
    tauto

/-- Rotating a closed polygon to start at `w + ∑A` keeps its vertex set. -/
private theorem wid_verts_rotate (A B : List (ℝ × ℝ × ℝ)) (w : ℝ × ℝ)
    (hY : wulffPolyYSum (A ++ B) = 0) (u : ℝ × ℝ) :
    u ∈ wulffPolyVerts w (A ++ B) ↔ u ∈ wulffPolyVerts (w + wulffPolyYSum A) (B ++ A) := by
  have hw : w + wulffPolyYSum A + wulffPolyYSum B = w := by
    rw [add_assoc, ← ysum_append, hY, add_zero]
  rw [wid_verts_append, wid_verts_append, hw]
  tauto

/-- Zero-length entries only duplicate vertices. -/
private theorem wid_verts_filter (u : ℝ × ℝ) : ∀ (T : List (ℝ × ℝ × ℝ)) (w : ℝ × ℝ),
    u ∈ wulffPolyVerts w T ↔ u ∈ wulffPolyVerts w (T.filter fun t => t.2.2 ≠ 0)
  | [], _ => Iff.rfl
  | t :: T, w => by
    by_cases ht : t.2.2 = 0
    · rw [List.filter_cons_of_neg (by simpa using ht)]
      simp only [wulffPolyVerts, ht, zero_smul, add_zero, List.mem_cons]
      rw [← wid_verts_filter u T w]
      constructor
      · rintro (rfl | h)
        exacts [wid_head_mem T _, h]
      · exact Or.inr
    · rw [List.filter_cons_of_pos (by simpa using ht)]
      simp only [wulffPolyVerts, List.mem_cons]
      rw [wid_verts_filter u T]

private theorem wid_ysum_filter : ∀ T : List (ℝ × ℝ × ℝ),
    wulffPolyYSum (T.filter fun t => t.2.2 ≠ 0) = wulffPolyYSum T
  | [] => rfl
  | t :: T => by
    by_cases ht : t.2.2 = 0
    · rw [List.filter_cons_of_neg (by simpa using ht), ysum_cons, ht, zero_smul, zero_add,
        wid_ysum_filter T]
    · rw [List.filter_cons_of_pos (by simpa using ht), ysum_cons, ysum_cons, wid_ysum_filter T]

private theorem wid_verts_congr : ∀ (T T' : List (ℝ × ℝ × ℝ)) (w : ℝ × ℝ),
    wulffPolyEdgesY T = wulffPolyEdgesY T' → wulffPolyVerts w T = wulffPolyVerts w T'
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [wulffPolyEdgesY] at h
  | _ :: _, [], _, h => by simp [wulffPolyEdgesY] at h
  | t :: T, t' :: T', w, h => by
    simp only [wulffPolyEdgesY, List.map_cons, List.cons.injEq] at h
    simp only [wulffPolyVerts, h.1]
    rw [wid_verts_congr T T' _ h.2]

private theorem wid_verts_shift (c : ℝ × ℝ) : ∀ (T : List (ℝ × ℝ × ℝ)) (w : ℝ × ℝ),
    wulffPolyVerts (c + w) T = (wulffPolyVerts w T).map (c + ·)
  | [], _ => rfl
  | t :: T, w => by
    simp only [wulffPolyVerts, List.map_cons]
    rw [add_assoc, wid_verts_shift c T]

private theorem wid_verts_scale (k : ℝ) : ∀ (T : List (ℝ × ℝ × ℝ)) (w : ℝ × ℝ),
    wulffPolyVerts (k • w) (T.map fun t => (t.1, t.2.1, k * t.2.2)) =
      (wulffPolyVerts w T).map (k • ·)
  | [], _ => rfl
  | t :: T, w => by
    simp only [List.map_cons, wulffPolyVerts]
    rw [← wid_verts_scale k T, smul_add, smul_smul]

/-! ### Per-direction lengths -/

private theorem wid_len_zero (ψ : ℝ) : ∀ T : List (ℝ × ℝ × ℝ),
    (∀ s ∈ T, wulffPolyDir s.1 ≠ wulffPolyDir ψ) →
    (T.map fun s => if wulffPolyDir s.1 = wulffPolyDir ψ then s.2.2 else 0).sum = 0
  | [], _ => rfl
  | s :: T, h => by
    rw [List.map_cons, List.sum_cons, ite_eq_right (h s (by simp)),
      wid_len_zero ψ T (fun s hs => h s (by simp [hs])), add_zero]

private theorem wid_len_mem (ψ : ℝ) : ∀ T : List (ℝ × ℝ × ℝ),
    T.Pairwise (fun s t => wulffPolyDir s.1 ≠ wulffPolyDir t.1) →
    ∀ t ∈ T, wulffPolyDir t.1 = wulffPolyDir ψ →
    (T.map fun s => if wulffPolyDir s.1 = wulffPolyDir ψ then s.2.2 else 0).sum = t.2.2
  | [], _, t, ht, _ => by simp at ht
  | s :: T, hP, t, ht, htψ => by
    rw [List.pairwise_cons] at hP
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ht with hts | ht
    · subst hts
      rw [ite_eq_left htψ, wid_len_zero ψ T (fun s hs h => hP.1 s hs (htψ.trans h.symm)), add_zero]
    · rw [ite_eq_right (fun h => hP.1 t ht (h.trans htψ.symm)), zero_add]
      exact wid_len_mem ψ T hP.2 t ht htψ

private theorem wid_len_exists (ψ : ℝ) (T : List (ℝ × ℝ × ℝ))
    (h : (T.map fun s => if wulffPolyDir s.1 = wulffPolyDir ψ then s.2.2 else 0).sum ≠ 0) :
    ∃ t ∈ T, wulffPolyDir t.1 = wulffPolyDir ψ := by
  by_contra hne
  exact h (wid_len_zero ψ T fun s hs e => hne ⟨s, hs, e⟩)

/-- Per-direction lengths of a polygon whose entries carry the walk's per-direction lengths. -/
private theorem wid_len_walk (L : List (ℝ × ℝ)) (T : List (ℝ × ℝ × ℝ))
    (hP : T.Pairwise (fun s t => wulffPolyDir s.1 ≠ wulffPolyDir t.1))
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.2) (ψ : ℝ) :
    (T.map fun t => if wulffPolyDir t.1 = wulffPolyDir ψ then t.2.2 else 0).sum =
      wulffWalkLength L ψ := by
  by_cases h : ∃ t ∈ T, wulffPolyDir t.1 = wulffPolyDir ψ
  · obtain ⟨t, ht, htψ⟩ := h
    rw [wid_len_mem ψ T hP t ht htψ, ← hlen t ht]
    unfold wulffWalkLength
    rw [htψ]
  · rw [wid_len_zero ψ T fun t ht e => h ⟨t, ht, e⟩]
    unfold wulffWalkLength
    refine (List.sum_eq_zero fun x hx => ?_).symm
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    rw [ite_eq_right]
    intro heψ
    obtain ⟨t, ht, het⟩ := hdir e he
    exact h ⟨t, ht, het.symm.trans heψ⟩

/-! ### The identification lemma -/

private noncomputable def widKey (t : ℝ × ℝ × ℝ) : ℝ × ℝ := (widR t.1, t.2.2)

/-- One inclusion of the key sets of the nonzero entries. -/
private theorem wid_key_mem (T₁ T₂ : List (ℝ × ℝ × ℝ))
    (hP₁ : T₁.Pairwise (fun s t => wulffPolyDir s.1 ≠ wulffPolyDir t.1))
    (hP₂ : T₂.Pairwise (fun s t => wulffPolyDir s.1 ≠ wulffPolyDir t.1))
    (hlen : ∀ ψ : ℝ, (T₁.map fun t => if wulffPolyDir t.1 = wulffPolyDir ψ then t.2.2 else 0).sum =
      (T₂.map fun t => if wulffPolyDir t.1 = wulffPolyDir ψ then t.2.2 else 0).sum)
    (p : ℝ × ℝ) (hp : p ∈ (T₁.filter fun t => t.2.2 ≠ 0).map widKey) :
    p ∈ (T₂.filter fun t => t.2.2 ≠ 0).map widKey := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
  rw [List.mem_filter] at ht
  have hy : t.2.2 ≠ 0 := by simpa using ht.2
  have h1 := wid_len_mem t.1 T₁ hP₁ t ht.1 rfl
  rw [hlen] at h1
  obtain ⟨t', ht', htt⟩ := wid_len_exists t.1 T₂ (by rw [h1]; exact hy)
  have h2 := wid_len_mem t.1 T₂ hP₂ t' ht' htt
  rw [h2] at h1
  refine List.mem_map.mpr ⟨t', List.mem_filter.mpr ⟨ht', by simpa [h1] using hy⟩, ?_⟩
  simp only [widKey, wid_r_eq_of_dir htt, h1]

/-- **Vertex sets of polygons with equal per-direction lengths are translates.** -/
theorem wulff_poly_verts_translate (w₁ w₂ : ℝ × ℝ) (T₁ T₂ : List (ℝ × ℝ × ℝ))
    (hA₁ : WulffPolyAngles (T₁.map Prod.fst)) (hA₂ : WulffPolyAngles (T₂.map Prod.fst))
    (hY₁ : wulffPolyYSum T₁ = 0)
    (hlen : ∀ ψ : ℝ, (T₁.map fun t => if wulffPolyDir t.1 = wulffPolyDir ψ then t.2.2 else 0).sum =
      (T₂.map fun t => if wulffPolyDir t.1 = wulffPolyDir ψ then t.2.2 else 0).sum) :
    ∃ c : ℝ × ℝ, {u | u ∈ wulffPolyVerts w₁ T₁} = c +ᵥ {u | u ∈ wulffPolyVerts w₂ T₂} := by
  have hD₁ := wid_dirs T₁ hA₁
  have hD₂ := wid_dirs T₂ hA₂
  -- rotations sorted by reduced angle
  have hrot : ∀ (T : List (ℝ × ℝ × ℝ)), WulffPolyAngles (T.map Prod.fst) →
      ∃ A B : List (ℝ × ℝ × ℝ), T.filter (fun t => t.2.2 ≠ 0) = A ++ B ∧
        ((B ++ A).map widKey).Pairwise (fun p q => p.1 < q.1) := by
    intro T hA
    obtain ⟨m, hP, hB⟩ := wid_angles T hA
    have hsub : List.Sublist (T.filter fun t => t.2.2 ≠ 0) T := List.filter_sublist
    obtain ⟨A, B, hAB, hS⟩ := wid_rotate _ m (hP.sublist (hsub.map Prod.fst))
      (fun t ht => hB t (hsub.subset ht))
    exact ⟨A, B, hAB, List.pairwise_map.mpr hS⟩
  obtain ⟨A₁, B₁, hAB₁, hS₁⟩ := hrot T₁ hA₁
  obtain ⟨A₂, B₂, hAB₂, hS₂⟩ := hrot T₂ hA₂
  -- the sorted key lists coincide
  have hmem : ∀ (X Y : List (ℝ × ℝ × ℝ)) (T : List (ℝ × ℝ × ℝ)),
      T.filter (fun t => t.2.2 ≠ 0) = X ++ Y → ∀ p, p ∈ (Y ++ X).map widKey ↔
        p ∈ (T.filter fun t => t.2.2 ≠ 0).map widKey := by
    intro X Y T h p
    rw [h]
    exact (List.perm_append_comm.map widKey).mem_iff
  have hnd : ∀ C : List (ℝ × ℝ), C.Pairwise (fun p q => p.1 < q.1) → C.Nodup := fun C hC =>
    hC.imp fun {p q} h hpq => by rw [hpq] at h; exact lt_irrefl _ h
  have hC : (B₁ ++ A₁).map widKey = (B₂ ++ A₂).map widKey := by
    refine List.Perm.eq_of_pairwise (le := fun p q => p.1 < q.1)
      (fun a b _ _ h1 h2 => absurd (h1.trans h2) (lt_irrefl _)) hS₁ hS₂ ?_
    rw [List.perm_ext_iff_of_nodup (hnd _ hS₁) (hnd _ hS₂)]
    intro p
    rw [hmem A₁ B₁ T₁ hAB₁, hmem A₂ B₂ T₂ hAB₂]
    exact ⟨wid_key_mem T₁ T₂ hD₁ hD₂ hlen p,
      wid_key_mem T₂ T₁ hD₂ hD₁ (fun ψ => (hlen ψ).symm) p⟩
  have hE : ∀ X : List (ℝ × ℝ × ℝ), wulffPolyEdgesY X = (X.map widKey).map fun p => p.2 • wulffPolyDir p.1 := by
    intro X
    simp only [wulffPolyEdgesY, List.map_map]
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply, widKey, wid_dir_r]
  have hEq : wulffPolyEdgesY (B₁ ++ A₁) = wulffPolyEdgesY (B₂ ++ A₂) := by rw [hE, hE, hC]
  -- closure of both filtered lists
  have hYs : ∀ X Y : List (ℝ × ℝ × ℝ), wulffPolyYSum (X ++ Y) = (wulffPolyEdgesY (Y ++ X)).sum := by
    intro X Y
    show wulffPolyYSum (X ++ Y) = wulffPolyYSum (Y ++ X)
    rw [ysum_append, ysum_append, add_comm]
  have hZ₁ : wulffPolyYSum (A₁ ++ B₁) = 0 := by rw [← hAB₁, wid_ysum_filter, hY₁]
  have hZ₂ : wulffPolyYSum (A₂ ++ B₂) = 0 := by rw [hYs, ← hEq, ← hYs, hZ₁]
  have key₁ : ∀ u, u ∈ wulffPolyVerts w₁ T₁ ↔
      u ∈ wulffPolyVerts (w₁ + wulffPolyYSum A₁) (B₂ ++ A₂) := by
    intro u
    rw [wid_verts_filter u T₁, hAB₁, wid_verts_rotate A₁ B₁ w₁ hZ₁, wid_verts_congr _ _ _ hEq]
  have key₂ : ∀ u, u ∈ wulffPolyVerts w₂ T₂ ↔
      u ∈ wulffPolyVerts (w₂ + wulffPolyYSum A₂) (B₂ ++ A₂) := by
    intro u
    rw [wid_verts_filter u T₂, hAB₂, wid_verts_rotate A₂ B₂ w₂ hZ₂]
  have hshift : wulffPolyVerts (w₁ + wulffPolyYSum A₁) (B₂ ++ A₂) =
      (wulffPolyVerts (w₂ + wulffPolyYSum A₂) (B₂ ++ A₂)).map
        (((w₁ + wulffPolyYSum A₁) - (w₂ + wulffPolyYSum A₂)) + ·) := by
    rw [← wid_verts_shift, sub_add_cancel]
  refine ⟨(w₁ + wulffPolyYSum A₁) - (w₂ + wulffPolyYSum A₂), Set.ext fun u => ?_⟩
  simp only [Set.mem_ofPred_eq, Set.mem_vadd_set, vadd_eq_add, key₁, key₂, hshift, List.mem_map]

/-- **Identification lemma.** Two admissible polygons, the first closed, with the same total edge
length in every direction have translated vertex hulls. -/
theorem wulff_poly_hull_translate (w₁ w₂ : ℝ × ℝ) (T₁ T₂ : List (ℝ × ℝ × ℝ))
    (hA₁ : WulffPolyAngles (T₁.map Prod.fst)) (hA₂ : WulffPolyAngles (T₂.map Prod.fst))
    (hY₁ : wulffPolyYSum T₁ = 0)
    (hlen : ∀ ψ : ℝ, (T₁.map fun t => if wulffPolyDir t.1 = wulffPolyDir ψ then t.2.2 else 0).sum =
      (T₂.map fun t => if wulffPolyDir t.1 = wulffPolyDir ψ then t.2.2 else 0).sum) :
    ∃ c : ℝ × ℝ, convexHull ℝ {u | u ∈ wulffPolyVerts w₁ T₁} =
      c +ᵥ convexHull ℝ {u | u ∈ wulffPolyVerts w₂ T₂} := by
  obtain ⟨c, hc⟩ := wulff_poly_verts_translate w₁ w₂ T₁ T₂ hA₁ hA₂ hY₁ hlen
  exact ⟨c, by rw [hc, convexHull_vadd]⟩

/-! ### The literal hull forms -/

/-- **Hull of an equality walk, literal form.** Under the hypotheses of `wulff_walk_eq_hull_polygon`,
the vertex hull of `L` is a translate of the vertex hull of the `x`-polygon of `T`. -/
theorem wulff_walk_eq_hull_translate (v v' : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0)
    (hEq : wulffPolyShoelace v (wulffWalkEdges L) = wulffPolyShoelace v' (wulffPolyEdgesX T))
    (hS : 0 < wulffPolyShoelace v (wulffWalkEdges L)) :
    ∃ c : ℝ × ℝ, convexHull ℝ {u | u ∈ wulffWalkVerts v L} =
      c +ᵥ convexHull ℝ {u | u ∈ wulffPolyVerts v' (wulffPolyDiagX T)} := by
  obtain ⟨w, T', hA', -, hY', -, hdir', hlen', hK⟩ :=
    wulff_walk_eq_hull_polygon v v' T L hA hL hdir hlen hclosed hEq hS
  have hAx : WulffPolyAngles ((wulffPolyDiagX T).map Prod.fst) := by
    rw [wulffPolyDiagX, List.map_map]
    exact hA
  have hdirx : ∀ e ∈ L, ∃ t ∈ wulffPolyDiagX T, wulffPolyDir e.1 = wulffPolyDir t.1 := by
    intro e he
    obtain ⟨s, hs, hse⟩ := hdir e he
    exact ⟨(s.1, s.2.1, s.2.1), List.mem_map.mpr ⟨s, hs, rfl⟩, hse⟩
  have hlenx : ∀ t ∈ wulffPolyDiagX T, wulffWalkLength L t.1 = t.2.2 := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact hlen s hs
  obtain ⟨c, hc⟩ := wulff_poly_hull_translate w v' T' (wulffPolyDiagX T) hA' hAx hY' fun ψ => by
    rw [wid_len_walk L T' (wid_dirs T' hA') hdir' hlen' ψ,
      wid_len_walk L _ (wid_dirs _ hAx) hdirx hlenx ψ]
  exact ⟨c, hK.trans hc⟩

/-- **Equality case of the Lebesgue-area Wulff inequality, literal hull form.** For compact `W` with
`0` in its interior and a closed walk `L` with nonnegative lengths and positive shoelace sum, equality
`(2A(L)) · (2|W|) = E_W(L)²` implies that `W` is the vertex hull of an admissible convex closed polygon
`T` whose facet directions contain those of `L`, that the per-direction lengths of `L` are `k yᵢ` with
`k > 0`, and that `convexHull(vertices of L) = c + k • W` for some `c`. -/
theorem wulff_body_volume_energy_eq_translate (W : Set (ℝ × ℝ)) (hWc : IsCompact W)
    (h0 : (0 : ℝ × ℝ) ∈ interior W) (v : ℝ × ℝ) (L : List (ℝ × ℝ))
    (hL : ∀ e ∈ L, 0 ≤ e.2) (hclosed : wulffWalkSum L = 0)
    (hS : 0 < wulffPolyShoelace v (wulffWalkEdges L))
    (hEq : wulffPolyShoelace v (wulffWalkEdges L) * (2 * (MeasureTheory.volume W).toReal) =
      wulffWalkSetEnergy W L ^ 2) :
    ∃ (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (k : ℝ) (c : ℝ × ℝ),
      WulffPolyAngles (T.map Prod.fst) ∧ (∀ t ∈ T, 0 ≤ t.2.2) ∧ wulffPolyYSum T = 0 ∧
      0 < wulffPolyShoelace w (wulffPolyEdgesY T) ∧
      W = convexHull ℝ {u | u ∈ wulffPolyVerts w T} ∧
      (∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1) ∧
      0 < k ∧ (∀ t ∈ T, wulffWalkLength L t.1 = k * t.2.2) ∧
      convexHull ℝ {u | u ∈ wulffWalkVerts v L} = c +ᵥ k • W := by
  obtain ⟨w, T, k, w', T', hA, hy, hY, hpos, hW, hdir, hk, hlen, hA', -, hY', -, hdir', hlen', hK⟩ :=
    wulff_body_volume_energy_eq_hull W hWc h0 v L hL hclosed hS hEq
  set Tk := T.map fun t => (t.1, t.2.1, k * t.2.2) with hTk
  have hAk : WulffPolyAngles (Tk.map Prod.fst) := by
    rw [hTk, List.map_map]
    exact hA
  have hdirk : ∀ e ∈ L, ∃ t ∈ Tk, wulffPolyDir e.1 = wulffPolyDir t.1 := by
    intro e he
    obtain ⟨s, hs, hse⟩ := hdir e he
    exact ⟨(s.1, s.2.1, k * s.2.2), List.mem_map.mpr ⟨s, hs, rfl⟩, hse⟩
  have hlenk : ∀ t ∈ Tk, wulffWalkLength L t.1 = t.2.2 := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact hlen s hs
  obtain ⟨c, hc⟩ := wulff_poly_hull_translate w' (k • w) T' Tk hA' hAk hY' fun ψ => by
    rw [wid_len_walk L T' (wid_dirs T' hA') hdir' hlen' ψ,
      wid_len_walk L Tk (wid_dirs Tk hAk) hdirk hlenk ψ]
  have hset : {u | u ∈ wulffPolyVerts (k • w) Tk} = k • {u | u ∈ wulffPolyVerts w T} := by
    ext u
    simp only [hTk, wid_verts_scale, Set.mem_ofPred_eq, List.mem_map, Set.mem_smul_set]
  refine ⟨w, T, k, c, hA, hy, hY, hpos, hW, hdir, hk, hlen, ?_⟩
  rw [hK, hc, hset, convexHull_smul, ← hW]

end Coelestis.Surface
