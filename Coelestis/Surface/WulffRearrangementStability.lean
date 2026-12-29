import Coelestis.Surface.WulffPolygonStability

/-!
# SF-09 · Approximate equality in the rearrangement inequality; continuity of the convex polygon

**Theory.** Planar crystalline Wulff construction (rounds 1–17): admissible facet list `T`, closed
walk `L` with `ℓₖ ≥ 0`, edges in facet directions, per-direction lengths `xᵢ`, shoelace sum `S(L)`
and shoelace sum `Q(x) ≥ S(L)` of the convex rearrangement (`wulff_walk_area_le`). With `δ = Q(x) − S(L)`:
* `wulff_walk_block_deficit`: consecutive blocks satisfy `2 (∑B) × (∑C) ≥ −δ`;
* `wulff_walk_near_convex_position`: ordered vertex triples satisfy `2 (q − p) × (r − q) ≥ −δ`;
* `wulff_walk_near_support_line`: `2 ℓ (u × d − p × d) ≤ δ` for an edge `ℓ d` at `p`, vertex `u`;
* `wulff_walk_hull_energy_gap`: `S(L) ≤ E_K(L) ≤ S(L) + N δ / 2` for the vertex hull `K`;
* `wulff_poly_hull_lipschitz`: Hausdorff distance `≤ ‖a − λb‖ + ∑|xᵢ − λyᵢ|` between the vertex
  hull of the `x`-polygon at `a` and `λ` times that of the `y`-polygon at `b` (sup norm);
* `wulff_walk_rearrangement_near_wulff`: with `wulff_walk_deficit_stability`, the convex rearrangement of a walk is within
  `η` of `λW`, `λ = E_W(L)/(2|W|)`, with `C η² ≤ D` (Wulff deficit).

**Proof sketch.** Exchanging consecutive blocks changes the shoelace sum by `−2 (∑B) × (∑C)` and
keeps the lengths, so `wulff_walk_area_le` bounds it by `Q(x)`. Vertex triples and edge/vertex pairs are such
block pairs. The hull's support function is bounded through the half-plane containing the vertices,
and `S(L) = ∑ₖ ℓₖ (pₖ × dₖ)`. Polygon vertices are `a + ∑_{i<j} xᵢ dᵢ` with `‖dᵢ‖ ≤ 1`, and
`{p | ∃ q ∈ conv Q, ‖p − λq‖ ≤ η}` is convex. Cauchy–Schwarz turns `wulff_walk_deficit_stability` into `C η² ≤ D`.

Catalogue: SF-09 (numbering proposed after `wulff_walk_deficit_stability`).
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

open Set MeasureTheory

/-! ### Sums, shoelace sums and vertex lists (copies of round 11's private helpers) -/

private theorem wrs_sum_nil : wulffWalkSum [] = 0 := by simp [wulffWalkSum, wulffWalkEdges]

private theorem wrs_sum_cons (e : ℝ × ℝ) (L : List (ℝ × ℝ)) :
    wulffWalkSum (e :: L) = wulffWalkVec e + wulffWalkSum L := by
  simp [wulffWalkSum, wulffWalkEdges]

private theorem wrs_sum_append (A B : List (ℝ × ℝ)) :
    wulffWalkSum (A ++ B) = wulffWalkSum A + wulffWalkSum B := by
  simp [wulffWalkSum, wulffWalkEdges]

private theorem wrs_sh_append (w : ℝ × ℝ) (E F : List (ℝ × ℝ)) :
    wulffPolyShoelace w (E ++ F) = wulffPolyShoelace w E + wulffPolyShoelace (w + E.sum) F := by
  induction E generalizing w with
  | nil => simp [wulffPolyShoelace]
  | cons e E ih =>
    rw [List.cons_append, wulffPolyShoelace, wulffPolyShoelace, ih, List.sum_cons,
      ← add_assoc w e E.sum]
    ring

private theorem wrs_sh_shift (w c : ℝ × ℝ) (E : List (ℝ × ℝ)) :
    wulffPolyShoelace (w + c) E = wulffPolyShoelace w E + wulffPolyCross c E.sum := by
  induction E generalizing w with
  | nil => simp [wulffPolyShoelace, wulffPolyCross]
  | cons e E ih =>
    rw [wulffPolyShoelace, wulffPolyShoelace, show w + c + e = (w + e) + c by abel, ih,
      List.sum_cons]
    simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add]
    ring

private theorem wrs_sublist (p : ℝ × ℝ) (rest : List (ℝ × ℝ)) : ∀ (L : List (ℝ × ℝ)) (v : ℝ × ℝ),
    (p :: rest).Sublist (wulffWalkVerts v L) →
      ∃ A B, L = A ++ B ∧ p = v + wulffWalkSum A ∧ rest.Sublist (wulffWalkVerts p B)
  | [], v, h => by
    simp only [wulffWalkVerts] at h
    rcases List.sublist_cons_iff.mp h with h | ⟨r, hr, h⟩
    · exact absurd h (by simp)
    · obtain ⟨rfl, rfl⟩ := List.cons.inj hr
      refine ⟨[], [], rfl, by simp [wrs_sum_nil], ?_⟩
      rw [List.sublist_nil.mp h]
      exact List.nil_sublist _
  | e :: L, v, h => by
    simp only [wulffWalkVerts] at h
    rcases List.sublist_cons_iff.mp h with h | ⟨r, hr, h⟩
    · obtain ⟨A, B, hAB, hp, hr⟩ := wrs_sublist p rest L _ h
      refine ⟨e :: A, B, by rw [hAB]; rfl, ?_, hr⟩
      rw [hp, wrs_sum_cons, add_assoc]
    · obtain ⟨rfl, rfl⟩ := List.cons.inj hr
      refine ⟨[], e :: L, rfl, by simp [wrs_sum_nil], ?_⟩
      simp only [wulffWalkVerts]
      exact List.Sublist.cons _ h

private theorem wrs_mem (v u : ℝ × ℝ) (L : List (ℝ × ℝ)) (h : u ∈ wulffWalkVerts v L) :
    ∃ A B, L = A ++ B ∧ u = v + wulffWalkSum A := by
  obtain ⟨A, B, h1, h2, -⟩ := wrs_sublist u [] L v (List.singleton_sublist.mpr h)
  exact ⟨A, B, h1, h2⟩

private theorem wrs_mem_split (B : List (ℝ × ℝ)) :
    ∀ (A : List (ℝ × ℝ)) (v : ℝ × ℝ), v + wulffWalkSum A ∈ wulffWalkVerts v (A ++ B)
  | [], v => by
    cases B <;> simp [wulffWalkVerts, wrs_sum_nil]
  | a :: A, v => by
    simp only [List.cons_append, wulffWalkVerts, wrs_sum_cons, List.mem_cons]
    right
    rw [← add_assoc]
    exact wrs_mem_split B A _

private theorem wrs_halfplane_convex (d : ℝ × ℝ) (c : ℝ) :
    Convex ℝ {p : ℝ × ℝ | wulffPolyCross p d ≤ c} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at hx hy ⊢
  have h1 := mul_le_mul_of_nonneg_left hx ha
  have h2 := mul_le_mul_of_nonneg_left hy hb
  have e : (a * x.1 + b * y.1) * d.2 - (a * x.2 + b * y.2) * d.1 =
      a * (x.1 * d.2 - x.2 * d.1) + b * (y.1 * d.2 - y.2 * d.1) := by ring
  rw [e]
  calc a * (x.1 * d.2 - x.2 * d.1) + b * (y.1 * d.2 - y.2 * d.1) ≤ a * c + b * c := by linarith
    _ = c := by rw [← add_mul, hab, one_mul]

/-! ### Approximate convex position -/

theorem wulff_walk_block_deficit (v v' : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0)
    (A B C D : List (ℝ × ℝ)) (hsplit : L = A ++ (B ++ (C ++ D))) :
    -(wulffPolyShoelace v' (wulffPolyEdgesX T) - wulffPolyShoelace v (wulffWalkEdges L)) ≤
      2 * wulffPolyCross (wulffWalkSum B) (wulffWalkSum C) := by
  subst hsplit
  have hp : (A ++ (C ++ (B ++ D))).Perm (A ++ (B ++ (C ++ D))) := by
    refine List.Perm.append_left A ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right D
  have hL' : ∀ e ∈ A ++ (C ++ (B ++ D)), 0 ≤ e.2 := fun e he => hL e (hp.subset he)
  have hdir' : ∀ e ∈ A ++ (C ++ (B ++ D)), ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1 :=
    fun e he => hdir e (hp.subset he)
  have hlen' : ∀ t ∈ T, wulffWalkLength (A ++ (C ++ (B ++ D))) t.1 = t.2.1 := by
    intro t ht
    rw [← hlen t ht]
    unfold wulffWalkLength
    exact (hp.map _).sum_eq
  have hclosed' : wulffWalkSum (A ++ (C ++ (B ++ D))) = 0 := by
    rw [← hclosed]
    unfold wulffWalkSum wulffWalkEdges
    exact (hp.map _).sum_eq
  have hle := (wulff_walk_area_le v v' T _ hA hL' hdir' hlen' hclosed').2
  have key : ∀ (w : ℝ × ℝ) (EB EC ED : List (ℝ × ℝ)),
      wulffPolyShoelace w (EC ++ (EB ++ ED)) =
        wulffPolyShoelace w (EB ++ (EC ++ ED)) - 2 * wulffPolyCross EB.sum EC.sum := by
    intro w EB EC ED
    rw [wrs_sh_append, wrs_sh_append, wrs_sh_append, wrs_sh_append, wrs_sh_shift w EB.sum EC,
      wrs_sh_shift w EC.sum EB, show w + EC.sum + EB.sum = w + EB.sum + EC.sum by abel]
    simp only [wulffPolyCross]
    ring
  simp only [wulffWalkEdges, List.map_append] at hle ⊢
  rw [wrs_sh_append v (A.map wulffWalkVec) (C.map wulffWalkVec ++ _),
    key _ (B.map wulffWalkVec) (C.map wulffWalkVec) (D.map wulffWalkVec)] at hle
  rw [wrs_sh_append v (A.map wulffWalkVec) (B.map wulffWalkVec ++ _)]
  show _ ≤ 2 * wulffPolyCross (B.map wulffWalkVec).sum (C.map wulffWalkVec).sum
  linarith

private theorem wrs_deficit_nonneg (v v' : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0) :
    0 ≤ wulffPolyShoelace v' (wulffPolyEdgesX T) - wulffPolyShoelace v (wulffWalkEdges L) := by
  have := (wulff_walk_area_le v v' T L hA hL hdir hlen hclosed).2
  linarith

theorem wulff_walk_near_convex_position (v v' : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0) :
    ∀ p q r : ℝ × ℝ, [p, q, r].Sublist (wulffWalkVerts v L) →
      -(wulffPolyShoelace v' (wulffPolyEdgesX T) - wulffPolyShoelace v (wulffWalkEdges L)) ≤
        2 * wulffPolyCross (q - p) (r - q) := by
  intro p q r h
  obtain ⟨A, B0, h1, hp, h⟩ := wrs_sublist p [q, r] L v h
  obtain ⟨B, C0, h2, hq, h⟩ := wrs_sublist q [r] B0 p h
  obtain ⟨C, D, h3, hr, -⟩ := wrs_sublist r [] C0 q h
  have hsplit : L = A ++ (B ++ (C ++ D)) := by rw [h1, h2, h3]
  have hqp : q - p = wulffWalkSum B := by rw [hq]; abel
  have hrq : r - q = wulffWalkSum C := by rw [hr]; abel
  rw [hqp, hrq]
  exact wulff_walk_block_deficit v v' T L hA hL hdir hlen hclosed A B C D hsplit

private theorem wrs_alg_after (ℓ : ℝ) (w d s : ℝ × ℝ) :
    2 * ℓ * (wulffPolyCross (w + ℓ • d + s) d - wulffPolyCross w d) =
      -(2 * wulffPolyCross (ℓ • d) s) := by
  simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem wrs_alg_before (ℓ : ℝ) (w d s : ℝ × ℝ) :
    2 * ℓ * (wulffPolyCross w d - wulffPolyCross (w + s) d) =
      -(2 * wulffPolyCross s (ℓ • d)) := by
  simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem wulff_walk_near_support_line (v v' : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0)
    (A : List (ℝ × ℝ)) (e : ℝ × ℝ) (C : List (ℝ × ℝ)) (hsplit : L = A ++ e :: C) :
    ∀ u ∈ wulffWalkVerts v L,
      2 * e.2 * (wulffPolyCross u (wulffPolyDir e.1) -
          wulffPolyCross (v + wulffWalkSum A) (wulffPolyDir e.1)) ≤
        wulffPolyShoelace v' (wulffPolyEdgesX T) - wulffPolyShoelace v (wulffWalkEdges L) := by
  intro u hu
  obtain ⟨A', B', hL', rfl⟩ := wrs_mem v u L hu
  have hblock := wulff_walk_block_deficit v v' T L hA hL hdir hlen hclosed
  have hδ := wrs_deficit_nonneg v v' T L hA hL hdir hlen hclosed
  have hvec : wulffWalkSum [e] = e.2 • wulffPolyDir e.1 := by
    rw [wrs_sum_cons, wrs_sum_nil, add_zero]
    rfl
  rw [hsplit] at hL'
  rcases List.append_eq_append_iff.mp hL' with ⟨a', hA', hC'⟩ | ⟨c', hA', hB'⟩
  · cases a' with
    | nil =>
      rw [hA', List.append_nil, sub_self, mul_zero]
      exact hδ
    | cons x a'' =>
      rw [List.cons_append] at hC'
      obtain ⟨hx, hC⟩ := List.cons.inj hC'
      rw [← hx] at hA'
      have hb := hblock A [e] a'' B' (by simp [hsplit, hC])
      rw [hvec] at hb
      have hu : v + wulffWalkSum A' =
          v + wulffWalkSum A + e.2 • wulffPolyDir e.1 + wulffWalkSum a'' := by
        rw [hA', wrs_sum_append, wrs_sum_cons]
        simp only [wulffWalkVec]
        abel
      rw [hu, wrs_alg_after]
      linarith
  · have hb := hblock A' c' [e] C (by simp [hsplit, hA'])
    rw [hvec] at hb
    have hp : v + wulffWalkSum A = v + wulffWalkSum A' + wulffWalkSum c' := by
      rw [hA', wrs_sum_append, add_assoc]
    rw [hp, wrs_alg_before]
    linarith

theorem wulff_walk_hull_energy_gap (v v' : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0) :
    wulffPolyShoelace v (wulffWalkEdges L) ≤
        wulffWalkSetEnergy (convexHull ℝ {u | u ∈ wulffWalkVerts v L}) L ∧
      wulffWalkSetEnergy (convexHull ℝ {u | u ∈ wulffWalkVerts v L}) L ≤
        wulffPolyShoelace v (wulffWalkEdges L) + L.length *
          (wulffPolyShoelace v' (wulffPolyEdgesX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2 := by
  have hKc : IsCompact (convexHull ℝ {u | u ∈ wulffWalkVerts v L}) :=
    (List.finite_toSet (wulffWalkVerts v L)).isCompact_convexHull ℝ
  set K := convexHull ℝ {u | u ∈ wulffWalkVerts v L} with hKdef
  set δ := wulffPolyShoelace v' (wulffPolyEdgesX T) - wulffPolyShoelace v (wulffWalkEdges L)
    with hδdef
  have hδ : 0 ≤ δ := wrs_deficit_nonneg v v' T L hA hL hdir hlen hclosed
  have hbdd : ∀ ψ : ℝ, BddAbove ((fun p => wulffPolyCross p (wulffPolyDir ψ)) '' K) := by
    intro ψ
    refine (hKc.image ?_).bddAbove
    show Continuous fun p : ℝ × ℝ => p.1 * (wulffPolyDir ψ).2 - p.2 * (wulffPolyDir ψ).1
    exact (continuous_fst.mul continuous_const).sub (continuous_snd.mul continuous_const)
  have hvK : v ∈ K := subset_convexHull ℝ _ (show v ∈ wulffWalkVerts v L by
    cases L <;> simp [wulffWalkVerts])
  have hlow : ∀ (A : List (ℝ × ℝ)) (e : ℝ × ℝ) (C : List (ℝ × ℝ)), L = A ++ e :: C →
      wulffPolyCross (v + wulffWalkSum A) (wulffPolyDir e.1) ≤ wulffSetSupport K e.1 := by
    intro A e C hs
    refine le_csSup (hbdd e.1) ⟨v + wulffWalkSum A, subset_convexHull ℝ _ ?_, rfl⟩
    show v + wulffWalkSum A ∈ wulffWalkVerts v L
    rw [hs]
    exact wrs_mem_split _ A v
  have hup : ∀ (A : List (ℝ × ℝ)) (e : ℝ × ℝ) (C : List (ℝ × ℝ)), L = A ++ e :: C →
      e.2 * wulffSetSupport K e.1 ≤
        e.2 * wulffPolyCross (v + wulffWalkSum A) (wulffPolyDir e.1) + δ / 2 := by
    intro A e C hs
    rcases (hL e (by rw [hs]; simp)).lt_or_eq with he | he
    · have hsup : wulffSetSupport K e.1 ≤
          wulffPolyCross (v + wulffWalkSum A) (wulffPolyDir e.1) + δ / (2 * e.2) := by
        unfold wulffSetSupport
        refine csSup_le ⟨_, ⟨v, hvK, rfl⟩⟩ ?_
        rintro _ ⟨q, hq, rfl⟩
        refine convexHull_min (fun u hu => ?_) (wrs_halfplane_convex _ _) hq
        have h := wulff_walk_near_support_line v v' T L hA hL hdir hlen hclosed A e C hs u hu
        show wulffPolyCross u (wulffPolyDir e.1) ≤ _
        rw [← sub_le_iff_le_add', le_div_iff₀ (mul_pos two_pos he)]
        nlinarith [h]
      calc e.2 * wulffSetSupport K e.1 ≤
            e.2 * (wulffPolyCross (v + wulffWalkSum A) (wulffPolyDir e.1) + δ / (2 * e.2)) :=
            mul_le_mul_of_nonneg_left hsup he.le
        _ = e.2 * wulffPolyCross (v + wulffWalkSum A) (wulffPolyDir e.1) + δ / 2 := by
            field_simp
    · rw [← he, zero_mul, zero_mul, zero_add]
      linarith
  have key : ∀ (C A : List (ℝ × ℝ)), L = A ++ C →
      wulffPolyShoelace (v + wulffWalkSum A) (wulffWalkEdges C) ≤
          (C.map fun e => e.2 * wulffSetSupport K e.1).sum ∧
        (C.map fun e => e.2 * wulffSetSupport K e.1).sum ≤
          wulffPolyShoelace (v + wulffWalkSum A) (wulffWalkEdges C) + C.length * δ / 2 := by
    intro C
    induction C with
    | nil => intro A _; simp [wulffWalkEdges, wulffPolyShoelace]
    | cons e C ih =>
      intro A hs
      have hs' : L = (A ++ [e]) ++ C := by rw [hs]; simp
      have hsum : v + wulffWalkSum (A ++ [e]) = (v + wulffWalkSum A) + wulffWalkVec e := by
        rw [wrs_sum_append, wrs_sum_cons, wrs_sum_nil, add_zero, add_assoc]
      obtain ⟨ih1, ih2⟩ := ih (A ++ [e]) hs'
      rw [hsum] at ih1 ih2
      have hcr : wulffPolyCross (v + wulffWalkSum A) (v + wulffWalkSum A + wulffWalkVec e) =
          e.2 * wulffPolyCross (v + wulffWalkSum A) (wulffPolyDir e.1) := by
        simp only [wulffWalkVec, wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul]
        ring
      have hl := hlow A e C hs
      have hu := hup A e C hs
      have he0 := hL e (by rw [hs]; simp)
      have hm := mul_le_mul_of_nonneg_left hl he0
      simp only [wulffWalkEdges, List.map_cons, List.sum_cons, List.length_cons] at ih1 ih2 ⊢
      rw [wulffPolyShoelace, hcr]
      push_cast
      constructor <;> nlinarith
  unfold wulffWalkSetEnergy
  have h := key L [] (by simp)
  rw [wrs_sum_nil, add_zero] at h
  exact ⟨h.1, by linarith [h.2]⟩

/-! ### Continuity of the convex polygon in its lengths -/

private theorem wrs_dir_norm (φ : ℝ) : ‖wulffPolyDir φ‖ ≤ 1 := by
  rw [Prod.norm_def]
  simp only [wulffPolyDir, Real.norm_eq_abs]
  exact max_le (abs_cos_le_one φ) (abs_sin_le_one φ)

private theorem wrs_abs_sum_nonneg (lam : ℝ) (U : List (ℝ × ℝ × ℝ)) :
    0 ≤ (U.map fun t => |t.2.1 - lam * t.2.2|).sum :=
  List.sum_nonneg fun a ha => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 ha
    exact abs_nonneg _

private theorem wrs_verts_close (lam : ℝ) : ∀ (U : List (ℝ × ℝ × ℝ)) (a b : ℝ × ℝ),
    (∀ p ∈ wulffPolyVerts a (wulffPolyDiagX U), ∃ q ∈ wulffPolyVerts b U,
        ‖p - lam • q‖ ≤ ‖a - lam • b‖ + (U.map fun t => |t.2.1 - lam * t.2.2|).sum) ∧
    (∀ q ∈ wulffPolyVerts b U, ∃ p ∈ wulffPolyVerts a (wulffPolyDiagX U),
        ‖p - lam • q‖ ≤ ‖a - lam • b‖ + (U.map fun t => |t.2.1 - lam * t.2.2|).sum)
  | [], a, b => by
    simp only [wulffPolyDiagX, List.map_nil, wulffPolyVerts, List.mem_singleton, List.sum_nil,
      add_zero]
    exact ⟨fun p hp => ⟨b, rfl, by rw [hp]⟩, fun q hq => ⟨a, rfl, by rw [hq]⟩⟩
  | t :: U, a, b => by
    obtain ⟨ih1, ih2⟩ := wrs_verts_close lam U (a + t.2.1 • wulffPolyDir t.1)
      (b + t.2.2 • wulffPolyDir t.1)
    have hstep : ‖(a + t.2.1 • wulffPolyDir t.1) - lam • (b + t.2.2 • wulffPolyDir t.1)‖ ≤
        ‖a - lam • b‖ + |t.2.1 - lam * t.2.2| := by
      have e : (a + t.2.1 • wulffPolyDir t.1) - lam • (b + t.2.2 • wulffPolyDir t.1) =
          (a - lam • b) + (t.2.1 - lam * t.2.2) • wulffPolyDir t.1 := by
        rw [smul_add, sub_smul, mul_smul]
        abel
      rw [e]
      have h1 := norm_add_le (a - lam • b) ((t.2.1 - lam * t.2.2) • wulffPolyDir t.1)
      rw [norm_smul, Real.norm_eq_abs] at h1
      have h2 := mul_le_mul_of_nonneg_left (wrs_dir_norm t.1) (abs_nonneg (t.2.1 - lam * t.2.2))
      linarith
    have hS0 := wrs_abs_sum_nonneg lam U
    have hn0 := norm_nonneg (a - lam • b)
    have hab := abs_nonneg (t.2.1 - lam * t.2.2)
    have hdx : wulffPolyDiagX (t :: U) = (t.1, t.2.1, t.2.1) :: wulffPolyDiagX U := rfl
    rw [hdx]
    simp only [wulffPolyVerts, List.mem_cons, List.map_cons, List.sum_cons]
    constructor
    · rintro p (rfl | hp)
      · exact ⟨b, Or.inl rfl, by linarith⟩
      · obtain ⟨q, hq, hpq⟩ := ih1 p hp
        exact ⟨q, Or.inr hq, by linarith⟩
    · rintro q (rfl | hq)
      · exact ⟨a, Or.inl rfl, by linarith⟩
      · obtain ⟨p, hp, hpq⟩ := ih2 q hq
        exact ⟨p, Or.inr hp, by linarith⟩

private theorem wrs_comb (lam a b : ℝ) (x y qx qy : ℝ × ℝ) :
    a • x + b • y - lam • (a • qx + b • qy) = a • (x - lam • qx) + b • (y - lam • qy) := by
  simp only [smul_sub, smul_add, smul_comm lam a, smul_comm lam b]
  abel

private theorem wrs_comb_le {η a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (u w : ℝ × ℝ) (hu : ‖u‖ ≤ η) (hw : ‖w‖ ≤ η) : ‖a • u + b • w‖ ≤ η := by
  calc ‖a • u + b • w‖ ≤ ‖a • u‖ + ‖b • w‖ := norm_add_le _ _
    _ = a * ‖u‖ + b * ‖w‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * η + b * η :=
        add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hw hb)
    _ = η := by rw [← add_mul, hab, one_mul]

private theorem wrs_hull_near (lam η : ℝ) (P Q : List (ℝ × ℝ))
    (h : ∀ p ∈ P, ∃ q ∈ Q, ‖p - lam • q‖ ≤ η) :
    ∀ p ∈ convexHull ℝ {u | u ∈ P}, ∃ q ∈ convexHull ℝ {u | u ∈ Q}, ‖p - lam • q‖ ≤ η := by
  intro p hp
  refine (convexHull_min (t := {p | ∃ q ∈ convexHull ℝ {u | u ∈ Q}, ‖p - lam • q‖ ≤ η})
    ?_ ?_) hp
  · intro u hu
    obtain ⟨q, hq, h'⟩ := h u hu
    show ∃ q ∈ convexHull ℝ {u | u ∈ Q}, ‖u - lam • q‖ ≤ η
    exact ⟨q, subset_convexHull ℝ _ hq, h'⟩
  · intro x hx y hy a b ha hb hab
    obtain ⟨qx, hqx, hx'⟩ := hx
    obtain ⟨qy, hqy, hy'⟩ := hy
    show ∃ q ∈ convexHull ℝ {u | u ∈ Q}, ‖a • x + b • y - lam • q‖ ≤ η
    refine ⟨a • qx + b • qy, convex_convexHull ℝ _ hqx hqy ha hb hab, ?_⟩
    rw [wrs_comb]
    exact wrs_comb_le ha hb hab _ _ hx' hy'

private theorem wrs_hull_near' (lam η : ℝ) (P Q : List (ℝ × ℝ))
    (h : ∀ q ∈ Q, ∃ p ∈ P, ‖p - lam • q‖ ≤ η) :
    ∀ q ∈ convexHull ℝ {u | u ∈ Q}, ∃ p ∈ convexHull ℝ {u | u ∈ P}, ‖p - lam • q‖ ≤ η := by
  intro q hq
  refine (convexHull_min (t := {q | ∃ p ∈ convexHull ℝ {u | u ∈ P}, ‖p - lam • q‖ ≤ η})
    ?_ ?_) hq
  · intro u hu
    obtain ⟨p, hp, h'⟩ := h u hu
    show ∃ p ∈ convexHull ℝ {u | u ∈ P}, ‖p - lam • u‖ ≤ η
    exact ⟨p, subset_convexHull ℝ _ hp, h'⟩
  · intro x hx y hy a b ha hb hab
    obtain ⟨px, hpx, hx'⟩ := hx
    obtain ⟨py, hpy, hy'⟩ := hy
    show ∃ p ∈ convexHull ℝ {u | u ∈ P}, ‖p - lam • (a • x + b • y)‖ ≤ η
    refine ⟨a • px + b • py, convex_convexHull ℝ _ hpx hpy ha hb hab, ?_⟩
    rw [wrs_comb]
    exact wrs_comb_le ha hb hab _ _ hx' hy'

theorem wulff_poly_hull_lipschitz (lam : ℝ) (U : List (ℝ × ℝ × ℝ)) (a b : ℝ × ℝ) :
    (∀ p ∈ convexHull ℝ {u | u ∈ wulffPolyVerts a (wulffPolyDiagX U)},
      ∃ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts b U},
        ‖p - lam • q‖ ≤ ‖a - lam • b‖ + (U.map fun t => |t.2.1 - lam * t.2.2|).sum) ∧
    (∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts b U},
      ∃ p ∈ convexHull ℝ {u | u ∈ wulffPolyVerts a (wulffPolyDiagX U)},
        ‖p - lam • q‖ ≤ ‖a - lam • b‖ + (U.map fun t => |t.2.1 - lam * t.2.2|).sum) :=
  ⟨wrs_hull_near _ _ _ _ (wrs_verts_close lam U a b).1,
    wrs_hull_near' _ _ _ _ (wrs_verts_close lam U a b).2⟩

/-! ### The convex rearrangement of a nearly optimal walk -/

private theorem wrs_verts_congr : ∀ (U T : List (ℝ × ℝ × ℝ)) (b : ℝ × ℝ),
    U.map (fun t => (t.1, t.2.2)) = T.map (fun t => (t.1, t.2.2)) →
      wulffPolyVerts b U = wulffPolyVerts b T
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | u :: U, t :: T, b, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [wulffPolyVerts]
    rw [h1, h2, wrs_verts_congr U T _ h3]

private theorem wrs_cs {α : Type*} (f : α → ℝ) : ∀ U : List α,
    (U.map fun t => |f t|).sum ^ 2 ≤ U.length * (U.map fun t => f t ^ 2).sum
  | [] => by simp
  | t :: U => by
    have ih := wrs_cs f U
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    have hs : 0 ≤ (U.map fun t => |f t|).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
        exact abs_nonneg _
    have hS : 0 ≤ (U.map fun t => f t ^ 2).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
        exact sq_nonneg _
    set s := (U.map fun t => |f t|).sum
    set S := (U.map fun t => f t ^ 2).sum
    set n : ℝ := (U.length : ℝ) with hn
    have hn0 : 0 ≤ n := Nat.cast_nonneg _
    have ha : |f t| ^ 2 = f t ^ 2 := sq_abs _
    have ha0 := abs_nonneg (f t)
    have key : 2 * |f t| * s ≤ n * |f t| ^ 2 + S := by
      rcases hn0.eq_or_lt with h0 | hpos
      · rw [← h0] at ih ⊢
        have : s = 0 := le_antisymm (by nlinarith) hs
        rw [this]
        nlinarith
      · have h2 : n * (2 * |f t| * s) ≤ n * (n * |f t| ^ 2 + S) := by
          nlinarith [sq_nonneg (n * |f t| - s)]
        exact le_of_mul_le_mul_left h2 hpos
    rw [ha] at key
    nlinarith [key, ih, ha]

theorem wulff_walk_rearrangement_near_wulff (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hpos : 0 < wulffPolyShoelace w (wulffPolyEdgesY T))
    (W : Set (ℝ × ℝ)) (hWdef : W = convexHull ℝ {u | u ∈ wulffPolyVerts w T}) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : ℝ × ℝ) (L : List (ℝ × ℝ)), (∀ e ∈ L, 0 ≤ e.2) →
      wulffWalkSum L = 0 →
      ∃ T' : List (ℝ × ℝ × ℝ),
        T'.map (fun t => (t.1, t.2.2)) = T.map (fun t => (t.1, t.2.2)) ∧
        (∀ t ∈ T', 0 ≤ t.2.1) ∧ wulffPolyXSum T' = 0 ∧
        wulffWalkSetEnergy W L = wulffPolyMixed T' ∧
        wulffPolyShoelace v (wulffWalkEdges L) ≤ wulffPolyShoelace v (wulffPolyEdgesX T') ∧
        ∀ lam η : ℝ, lam = wulffWalkSetEnergy W L / (2 * (volume W).toReal) →
          η = (T'.map fun t => |t.2.1 - lam * t.2.2|).sum →
          C * η ^ 2 ≤ wulffWalkSetEnergy W L ^ 2 -
              wulffPolyShoelace v (wulffWalkEdges L) * (2 * (volume W).toReal) ∧
          (∀ p ∈ convexHull ℝ {u | u ∈ wulffPolyVerts (lam • w) (wulffPolyDiagX T')},
            ∃ q ∈ W, ‖p - lam • q‖ ≤ η) ∧
          (∀ q ∈ W, ∃ p ∈ convexHull ℝ {u | u ∈ wulffPolyVerts (lam • w) (wulffPolyDiagX T')},
            ‖p - lam • q‖ ≤ η) := by
  have hvol : 2 * (volume W).toReal = wulffPolyShoelace w (wulffPolyEdgesY T) := by
    rw [hWdef, wulff_polygon_volume_eq w T hA hy hY hpos,
      ENNReal.toReal_ofReal (div_pos hpos two_pos).le]
    ring
  have hA2pos : 0 < 2 * (volume W).toReal := by rw [hvol]; exact hpos
  obtain ⟨c, hc, hstab⟩ := wulff_walk_deficit_stability w T hA hy hY hpos W hWdef
  refine ⟨c * (2 * (volume W).toReal) / (T.length + 1), by positivity, fun v L hL hcl => ?_⟩
  obtain ⟨T', hmap, hx, hX, hE, hS, hdev, -⟩ := hstab v L hL hcl
  refine ⟨T', hmap, hx, hX, hE, hS, fun lam η hlam hη => ⟨?_, ?_, ?_⟩⟩
  · set A2 := 2 * (volume W).toReal with hA2
    set E := wulffWalkSetEnergy W L with hEdef
    have hlen : T'.length = T.length := by
      have := congrArg List.length hmap
      simpa using this
    have hA2ne : A2 ≠ 0 := hA2pos.ne'
    have hcs := wrs_cs (fun t : ℝ × ℝ × ℝ => t.2.1 - lam * t.2.2) T'
    simp only [hlen] at hcs
    rw [← hη] at hcs
    have hterm : ∀ t : ℝ × ℝ × ℝ, (A2 * t.2.1 - E * t.2.2) ^ 2 =
        A2 ^ 2 * (t.2.1 - lam * t.2.2) ^ 2 := by
      intro t
      rw [hlam]
      field_simp
    simp only [hterm, List.sum_map_mul_left] at hdev
    set sq2 := (T'.map fun t => (t.2.1 - lam * t.2.2) ^ 2).sum
    have hsq0 : 0 ≤ sq2 :=
      List.sum_nonneg fun x hx => by
        obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
        exact sq_nonneg _
    have h1 : c * A2 * sq2 ≤ E ^ 2 - wulffPolyShoelace v (wulffWalkEdges L) * A2 := by
      have h' : A2 * (c * A2 * sq2) ≤ A2 * (E ^ 2 - wulffPolyShoelace v (wulffWalkEdges L) * A2) := by
        nlinarith [hdev]
      exact le_of_mul_le_mul_left h' hA2pos
    have hn : (0 : ℝ) < T.length + 1 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hn]
    have hcA : 0 ≤ c * A2 := by positivity
    calc c * A2 * η ^ 2 ≤ c * A2 * (T.length * sq2) := mul_le_mul_of_nonneg_left hcs hcA
      _ ≤ c * A2 * ((T.length + 1) * sq2) := by
          apply mul_le_mul_of_nonneg_left _ hcA
          nlinarith
      _ = (T.length + 1) * (c * A2 * sq2) := by ring
      _ ≤ (T.length + 1) * (E ^ 2 - wulffPolyShoelace v (wulffWalkEdges L) * A2) :=
          mul_le_mul_of_nonneg_left h1 hn.le
      _ = _ := by ring
  · intro p hp
    obtain ⟨q, hq, hpq⟩ := (wulff_poly_hull_lipschitz lam T' (lam • w) w).1 p hp
    refine ⟨q, ?_, ?_⟩
    · rw [hWdef, ← wrs_verts_congr T' T w hmap]
      exact hq
    · rw [sub_self, norm_zero, zero_add] at hpq
      rw [hη]
      exact hpq
  · intro q hq
    rw [hWdef, ← wrs_verts_congr T' T w hmap] at hq
    obtain ⟨p, hp, hpq⟩ := (wulff_poly_hull_lipschitz lam T' (lam • w) w).2 q hq
    rw [sub_self, norm_zero, zero_add] at hpq
    exact ⟨p, hp, by rw [hη]; exact hpq⟩

end Coelestis.Surface
