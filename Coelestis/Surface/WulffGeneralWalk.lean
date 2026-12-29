import Coelestis.Surface.WulffWalkRearrangement

/-!
# SF-09 · Wulff inequality for closed polygonal walks with arbitrary edge directions

**Theory.** Planar crystalline Wulff construction, as in `Surface.WulffPolygonMinkowski` and
`Surface.WulffWalkRearrangement`: admissible facet directions `dᵢ = (cos φᵢ, sin φᵢ)` (angles
increasing, consecutive gaps including the wrap-around gap in `(0, π)`), and a **convex** Wulff
polygon `W` with first vertex `w` and edge lengths `yᵢ ≥ 0` (closed, positive area). The competitor
is any closed polygonal walk `L = [(ψₖ, ℓₖ)]`, `ℓₖ ≥ 0`, with **arbitrary** edge directions. An edge
in direction `ψ` has outward normal `n(ψ) = (sin ψ, −cos ψ)` and anisotropic energy `ℓ · h_W(n(ψ))`,
where `h_W(n) = max_{p ∈ W} ⟨p, n⟩` is the support function of `W`. Since `⟨p, n(ψ)⟩ = p × (cos ψ,
sin ψ)` and a linear function on a polygon is maximal at a vertex, `h_W` is computed as the maximum
over the vertices of `W` (`wulffSupportFn`). This is the convex (crystalline) extension of the facet
tensions: at a facet direction it is the support number `γᵢ` (`wulff_support_fn_facet`).

**Results.**
* `wulff_support_fn_facet`: `h_W` at facet direction `φᵢ` equals `γᵢ = wᵢ × dᵢ`.
* `wulff_walk_cryst_energy_facet`: for walks with edges in the facet directions, the energy
  `∑ ℓₖ h_W(ψₖ)` equals the facet energy `∑ γᵢ (total length in dᵢ)` of `Surface.WulffWalkRearrangement`.
* `wulff_walk_facet_reduction`: every walk can be replaced by a walk with edges only in the facet
  directions, with the same edge sum, the same energy and no smaller shoelace sum: an edge
  `ℓ (cos ψ, sin ψ)` with `ψ` in the cone of two consecutive facet directions `dₐ, d_b` becomes the
  two-edge path `αℓ dₐ, βℓ d_b` (`α, β ≥ 0`).
* `wulff_general_walk_energy_sq`: the Wulff inequality `(2A(L)) (2A(W)) ≤ E(L)²` for every closed walk.
* `wulff_general_walk_minimizes`: among closed walks with the area of `W`, `W` has least energy.

**Assumptions.** Admissible facet angles; `W` closed and convex (`yᵢ ≥ 0`) with positive area; for
minimality the support numbers `γᵢ ≥ 0`. Walk lengths `ℓₖ ≥ 0`; signed shoelace area, so simple,
non-convex and self-intersecting walks are all allowed.

**Not covered.** Curved convex bodies and continuous surface tensions, dimension three. That the
convex hull of the vertices of `W` is all of the half-plane intersection `{p : ⟨p, nᵢ⟩ ≤ γᵢ}` is not
proved here (it is not needed: `h_W` is defined from the vertices).

**Proof sketch.** Every vertex `u` of the convex closed walk `W` satisfies `u × dᵢ ≤ wᵢ × dᵢ` for every
facet `i` (copied from `Surface.WulffPolygonEquality`, where it is private). Reduce `ψ` modulo `2π`
into `[φ₀, φ₀ + 2π)`; it lies between two consecutive facet angles `a ≤ θ ≤ b`, `b − a ∈ (0, π)`
(possibly the wrap-around pair), and `sin(b − a) d(θ) = sin(b − θ) dₐ + sin(θ − a) d_b`. With `v` the
common vertex of the two facets, `u × d(ψ) = α (u × dₐ) + β (u × d_b) ≤ v × d(ψ)`, so `h_W(ψ) =
v × d(ψ) = α γₐ + β γ_b`: the split edge has the same energy. Splitting `e = e₁ + e₂` adds
`e₁ × e₂ = αβℓ² sin(b − a) ≥ 0` to the shoelace sum. Then apply `wulff_walk_energy_sq`.

Catalogue: SF-09 (proposed SF-09.10–SF-09.11).

Proof author: Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

/-- Vertices `w, w + y₀d₀, …` of the polygon with first vertex `w` and edge list `T` (lengths
`yᵢ`), ending with the final vertex `w + ∑ yᵢdᵢ`. -/
noncomputable def wulffPolyVerts : ℝ × ℝ → List (ℝ × ℝ × ℝ) → List (ℝ × ℝ)
  | w, [] => [w]
  | w, t :: T => w :: wulffPolyVerts (w + t.2.2 • wulffPolyDir t.1) T

/-- Support function of the Wulff polygon at the outward normal `n(ψ) = (sin ψ, −cos ψ)`:
the maximum of `⟨p, n(ψ)⟩ = p × (cos ψ, sin ψ)` over its vertices. -/
noncomputable def wulffSupportFn (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (ψ : ℝ) : ℝ :=
  ((wulffPolyVerts w T).map fun p => wulffPolyCross p (wulffPolyDir ψ)).foldr max
    (wulffPolyCross w (wulffPolyDir ψ))

/-- Anisotropic (crystalline) energy `∑ₖ ℓₖ h_W(n(ψₖ))` of a polygonal walk with arbitrary edge
directions. -/
noncomputable def wulffWalkCrystEnergy (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L : List (ℝ × ℝ)) :
    ℝ :=
  (L.map fun e => e.2 * wulffSupportFn w T e.1).sum

/-! ### Copies of private helpers of `Surface.WulffPolygonEquality` -/

private theorem gw_cross_add_left (u v d : ℝ × ℝ) :
    wulffPolyCross (u + v) d = wulffPolyCross u d + wulffPolyCross v d := by
  simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add]; ring

private theorem gw_cross_ysum_cons (k : ℝ × ℝ × ℝ) (L : List (ℝ × ℝ × ℝ)) (a : ℝ) :
    wulffPolyCross (wulffPolyYSum (k :: L)) (wulffPolyDir a) =
      k.2.2 * sin (a - k.1) + wulffPolyCross (wulffPolyYSum L) (wulffPolyDir a) := by
  rw [ysum_cons]
  simp only [wulffPolyCross, wulffPolyDir, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, sin_sub]
  ring

private theorem gw_cross_ysum_append (A B : List (ℝ × ℝ × ℝ)) (d : ℝ × ℝ) :
    wulffPolyCross (wulffPolyYSum (A ++ B)) d =
      wulffPolyCross (wulffPolyYSum A) d + wulffPolyCross (wulffPolyYSum B) d := by
  rw [ysum_append, gw_cross_add_left]

private theorem gw_cross_ysum_nonneg (a : ℝ) : ∀ L : List (ℝ × ℝ × ℝ),
    (∀ k ∈ L, 0 ≤ k.2.2 * sin (a - k.1)) → 0 ≤ wulffPolyCross (wulffPolyYSum L) (wulffPolyDir a)
  | [], _ => by simp [ysum_nil, wulffPolyCross]
  | k :: L, h => by
    rw [gw_cross_ysum_cons]
    exact add_nonneg (h k (by simp))
      (gw_cross_ysum_nonneg a L (fun j hj => h j (List.mem_cons_of_mem _ hj)))

private theorem gw_cross_ysum_nonpos (a : ℝ) : ∀ L : List (ℝ × ℝ × ℝ),
    (∀ k ∈ L, k.2.2 * sin (a - k.1) ≤ 0) → wulffPolyCross (wulffPolyYSum L) (wulffPolyDir a) ≤ 0
  | [], _ => by simp [ysum_nil, wulffPolyCross]
  | k :: L, h => by
    rw [gw_cross_ysum_cons]
    exact add_nonpos (h k (by simp))
      (gw_cross_ysum_nonpos a L (fun j hj => h j (List.mem_cons_of_mem _ hj)))

private theorem gw_sin_nonneg_lo {x : ℝ} (h1 : -(2 * π) ≤ x) (h2 : x ≤ -π) : 0 ≤ sin x := by
  have := sin_nonneg_of_nonneg_of_le_pi (x := x + 2 * π) (by linarith) (by linarith)
  rwa [sin_add_two_pi] at this

private theorem gw_sin_nonpos_mid {x : ℝ} (h1 : -π ≤ x) (h2 : x ≤ 0) : sin x ≤ 0 := by
  have := sin_nonneg_of_nonneg_of_le_pi (x := -x) (by linarith) (by linarith)
  rw [sin_neg] at this
  linarith

private theorem gw_sin_nonpos_hi {x : ℝ} (h1 : π ≤ x) (h2 : x ≤ 2 * π) : sin x ≤ 0 := by
  have := sin_nonneg_of_nonneg_of_le_pi (x := x - π) (by linarith) (by linarith)
  rw [sin_sub_pi] at this
  linarith

private theorem gw_gaps_tail (x : ℝ) (L : List ℝ) (h : WulffPolyGaps (x :: L)) :
    WulffPolyGaps L := by
  rcases L with _ | ⟨y, L⟩
  · trivial
  · exact h.2

private theorem gw_gaps_head_lt : ∀ (x : ℝ) (L : List ℝ), WulffPolyGaps (x :: L) → ∀ y ∈ L, x < y
  | _, [], _, y, hy => absurd hy (by simp)
  | x, b :: L, h, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1.1
    · exact lt_trans h.1.1 (gw_gaps_head_lt b L h.2 y hy)

private theorem gw_gaps_mem_le_last : ∀ (x : ℝ) (L : List ℝ), WulffPolyGaps (x :: L) →
    ∀ y ∈ x :: L, y ≤ wulffPolyLast x L
  | x, [], _, y, hy => by rw [List.mem_singleton] at hy; rw [hy]; rfl
  | x, b :: L, h, y, hy => by
    have ih := gw_gaps_mem_le_last b L h.2
    rcases List.mem_cons.mp hy with rfl | hy
    · exact le_trans h.1.1.le (ih b (by simp))
    · exact ih y hy

private theorem gw_gaps_append_lt : ∀ (A B : List ℝ), WulffPolyGaps (A ++ B) →
    ∀ x ∈ A, ∀ y ∈ B, x < y
  | [], _, _, x, hx => absurd hx (by simp)
  | a :: A, B, h, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · intro y hy
      exact gw_gaps_head_lt x (A ++ B) h y (List.mem_append_right _ hy)
    · exact gw_gaps_append_lt A B (gw_gaps_tail a _ h) x hx

private theorem gw_angles_sep (K A B : List (ℝ × ℝ × ℝ)) (hA : WulffPolyAngles (K.map Prod.fst))
    (hK : K = A ++ B) (p q : ℝ × ℝ × ℝ) (hp : p ∈ A) (hq : q ∈ B) :
    p.1 < q.1 ∧ q.1 < p.1 + 2 * π := by
  obtain ⟨e, l, hel⟩ : ∃ e l, K.map Prod.fst = e :: l := by
    rcases h : K.map Prod.fst with _ | ⟨e, l⟩
    · rw [h] at hA; exact absurd hA (by simp [WulffPolyAngles])
    · exact ⟨e, l, rfl⟩
  rw [hel] at hA
  obtain ⟨hg, -, hspan⟩ := hA
  have hpK : p.1 ∈ e :: l := by rw [← hel, hK]; exact List.mem_map_of_mem (List.mem_append_left _ hp)
  have hqK : q.1 ∈ e :: l := by rw [← hel, hK]; exact List.mem_map_of_mem (List.mem_append_right _ hq)
  have hlt : p.1 < q.1 := by
    have hg' : WulffPolyGaps (A.map Prod.fst ++ B.map Prod.fst) := by
      rw [← List.map_append, ← hK, hel]; exact hg
    exact gw_gaps_append_lt _ _ hg' p.1 (List.mem_map_of_mem hp) q.1 (List.mem_map_of_mem hq)
  have hep : e ≤ p.1 := by
    rcases List.mem_cons.mp hpK with h | h
    · rw [h]
    · exact (gw_gaps_head_lt e l hg p.1 h).le
  have hql := gw_gaps_mem_le_last e l hg q.1 hqK
  exact ⟨hlt, by linarith⟩

private theorem gw_walk_vertex (K : List (ℝ × ℝ × ℝ)) (hA : WulffPolyAngles (K.map Prod.fst))
    (hy : ∀ k ∈ K, 0 ≤ k.2.2) (hY : wulffPolyYSum K = 0)
    (P Q P' Q' : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ) (h1 : K = P ++ Q) (h2 : K = P' ++ t :: Q') :
    wulffPolyCross (wulffPolyYSum P) (wulffPolyDir t.1) ≤
      wulffPolyCross (wulffPolyYSum P') (wulffPolyDir t.1) := by
  have h0 : wulffPolyCross (wulffPolyYSum K) (wulffPolyDir t.1) = 0 := by
    rw [hY]; simp [wulffPolyCross]
  have hyK : ∀ k ∈ K, 0 ≤ k.2.2 := hy
  rcases List.append_eq_append_iff.mp (h1.symm.trans h2) with ⟨M, hP', hQ⟩ | ⟨N, hP, hQ'⟩
  · have hK : K = P ++ M ++ t :: Q' := by rw [h1, hQ, List.append_assoc]
    have hyM : ∀ m ∈ M, 0 ≤ m.2.2 := fun m hm => hyK m (by rw [hK]; simp [hm])
    have hsepM : ∀ m ∈ M, m.1 < t.1 ∧ t.1 < m.1 + 2 * π := fun m hm =>
      gw_angles_sep K (P ++ M) (t :: Q') hA hK m t (List.mem_append_right _ hm) (by simp)
    rw [hP', ysum_append, gw_cross_add_left]
    suffices 0 ≤ wulffPolyCross (wulffPolyYSum M) (wulffPolyDir t.1) by linarith
    by_cases hall : ∀ m ∈ M, t.1 - π ≤ m.1
    · refine gw_cross_ysum_nonneg _ M fun m hm => mul_nonneg (hyM m hm) ?_
      have := hsepM m hm
      exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hall m hm])
    · push Not at hall
      obtain ⟨m, hm, hm'⟩ := hall
      have hPn : wulffPolyCross (wulffPolyYSum P) (wulffPolyDir t.1) ≤ 0 := by
        refine gw_cross_ysum_nonpos _ P fun p hp => mul_nonpos_of_nonneg_of_nonpos
          (hyK p (by rw [hK]; simp [hp])) ?_
        have s1 := gw_angles_sep K P (M ++ t :: Q') hA (by rw [hK, List.append_assoc]) p m hp
          (by simp [hm])
        have s2 := gw_angles_sep K P (M ++ t :: Q') hA (by rw [hK, List.append_assoc]) p t hp
          (by simp)
        exact gw_sin_nonpos_hi (by linarith) (by linarith)
      have hTn : wulffPolyCross (wulffPolyYSum (t :: Q')) (wulffPolyDir t.1) ≤ 0 := by
        refine gw_cross_ysum_nonpos _ _ fun q hq => mul_nonpos_of_nonneg_of_nonpos
          (hyK q (by rw [hK]; simp [hq])) ?_
        have s1 := gw_angles_sep K (P ++ M) (t :: Q') hA hK m q (List.mem_append_right _ hm) hq
        have s2 : t.1 ≤ q.1 := by
          rcases List.mem_cons.mp hq with rfl | hq
          · exact le_rfl
          · exact (gw_angles_sep K (P ++ M ++ [t]) Q' hA (by rw [hK]; simp) t q (by simp) hq).1.le
        exact gw_sin_nonpos_mid (by linarith) (by linarith)
      rw [hK, gw_cross_ysum_append, gw_cross_ysum_append] at h0
      linarith
  · have hK : K = P' ++ N ++ Q := by rw [h1, hP]
    have hyN : ∀ n ∈ N, 0 ≤ n.2.2 := fun n hn => hyK n (by rw [hK]; simp [hn])
    have hlo : ∀ n ∈ N, t.1 ≤ n.1 := by
      intro n hn
      have hn' : n ∈ t :: Q' := by rw [hQ']; exact List.mem_append_left _ hn
      rcases List.mem_cons.mp hn' with rfl | hq
      · exact le_rfl
      · exact (gw_angles_sep K (P' ++ [t]) Q' hA (by rw [h2]; simp) t n (by simp) hq).1.le
    rw [hP, ysum_append, gw_cross_add_left]
    suffices wulffPolyCross (wulffPolyYSum N) (wulffPolyDir t.1) ≤ 0 by linarith
    by_cases hall : ∀ n ∈ N, n.1 ≤ t.1 + π
    · refine gw_cross_ysum_nonpos _ N fun n hn => mul_nonpos_of_nonneg_of_nonpos (hyN n hn) ?_
      exact gw_sin_nonpos_mid (by linarith [hall n hn]) (by linarith [hlo n hn])
    · push Not at hall
      obtain ⟨n, hn, hn'⟩ := hall
      have htN : t ∈ N := by
        rcases N with _ | ⟨n0, N⟩
        · exact absurd hn (by simp)
        · simp only [List.cons_append, List.cons.injEq] at hQ'
          rw [hQ'.1]; simp
      have hPp : 0 ≤ wulffPolyCross (wulffPolyYSum P') (wulffPolyDir t.1) := by
        refine gw_cross_ysum_nonneg _ P' fun p hp => mul_nonneg (hyK p (by rw [hK]; simp [hp])) ?_
        have s1 := gw_angles_sep K P' (N ++ Q) hA (by rw [hK, List.append_assoc]) p n hp
          (by simp [hn])
        have s2 := gw_angles_sep K P' (N ++ Q) hA (by rw [hK, List.append_assoc]) p t hp
          (by simp [htN])
        exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hQp : 0 ≤ wulffPolyCross (wulffPolyYSum Q) (wulffPolyDir t.1) := by
        refine gw_cross_ysum_nonneg _ Q fun q hq => mul_nonneg (hyK q (by rw [hK]; simp [hq])) ?_
        have s1 := gw_angles_sep K (P' ++ N) Q hA hK n q (List.mem_append_right _ hn) hq
        have s2 := gw_angles_sep K (P' ++ N) Q hA hK t q (List.mem_append_right _ htN) hq
        exact gw_sin_nonneg_lo (by linarith) (by linarith)
      rw [hK, gw_cross_ysum_append, gw_cross_ysum_append] at h0
      linarith

/-! ### Small algebra -/

private theorem gw_cross_dir (a b : ℝ) :
    wulffPolyCross (wulffPolyDir a) (wulffPolyDir b) = sin (b - a) := by
  simp only [wulffPolyCross, wulffPolyDir, sin_sub]
  ring

private theorem gw_dir_ne {a b : ℝ} (hab : a < b) (hba : b - a < 2 * π) :
    wulffPolyDir a ≠ wulffPolyDir b := by
  intro h
  have hc : cos a = cos b := congrArg Prod.fst h
  have hs : sin a = sin b := congrArg Prod.snd h
  have h1 : cos (b - a) = 1 := by
    rw [cos_sub, ← hc, ← hs]
    linear_combination sin_sq_add_cos_sq a
  have := (cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) hba).mp h1
  linarith

private theorem gw_cross_comb (u p q : ℝ × ℝ) (α β : ℝ) :
    wulffPolyCross u (α • p + β • q) = α * wulffPolyCross u p + β * wulffPolyCross u q := by
  simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem gw_cross_smul (a b : ℝ) (p q : ℝ × ℝ) :
    wulffPolyCross (a • p) (b • q) = a * b * wulffPolyCross p q := by
  simp only [wulffPolyCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem gw_cross_self_smul (u d : ℝ × ℝ) (c : ℝ) :
    wulffPolyCross (u + c • d) d = wulffPolyCross u d := by
  simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem gw_shoelace_split (v p q : ℝ × ℝ) :
    wulffPolyCross v (v + (p + q)) + wulffPolyCross p q =
      wulffPolyCross v (v + p) + wulffPolyCross (v + p) (v + (p + q)) := by
  simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add]
  ring

/-- `sin(b − a) d(θ) = sin(b − θ) dₐ + sin(θ − a) d_b`, so a direction between `a` and `b`
(`0 < b − a < π`) is a nonnegative combination of `dₐ` and `d_b`. -/
private theorem gw_cone_trig {a b θ : ℝ} (hab : a < b) (hba : b - a < π) (haθ : a ≤ θ)
    (hθb : θ ≤ b) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ wulffPolyDir θ = α • wulffPolyDir a + β • wulffPolyDir b := by
  have hs : 0 < sin (b - a) := sin_pos_of_pos_of_lt_pi (by linarith) hba
  refine ⟨sin (b - θ) / sin (b - a), sin (θ - a) / sin (b - a),
    div_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) hs.le,
    div_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) hs.le, ?_⟩
  have h1 : sin (b - a) * cos θ = sin (b - θ) * cos a + sin (θ - a) * cos b := by
    simp only [sin_sub]; ring
  have h2 : sin (b - a) * sin θ = sin (b - θ) * sin a + sin (θ - a) * sin b := by
    simp only [sin_sub]; ring
  simp only [wulffPolyDir, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
  constructor
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hs.ne']
    linarith
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hs.ne']
    linarith

/-! ### Vertices and the support function -/

private theorem gw_mem_verts : ∀ (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (u : ℝ × ℝ),
    u ∈ wulffPolyVerts w T → ∃ P Q, T = P ++ Q ∧ u = w + wulffPolyYSum P
  | w, [], u, h => ⟨[], [], rfl, by
      simp only [wulffPolyVerts, List.mem_singleton] at h; rw [h, ysum_nil, add_zero]⟩
  | w, t :: T, u, h => by
    simp only [wulffPolyVerts, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨[], t :: T, rfl, by rw [ysum_nil, add_zero]⟩
    · obtain ⟨P, Q, hPQ, rfl⟩ := gw_mem_verts _ T u h
      exact ⟨t :: P, Q, by rw [hPQ]; rfl, by rw [ysum_cons, add_assoc]⟩

private theorem gw_verts_mem : ∀ (w : ℝ × ℝ) (P Q : List (ℝ × ℝ × ℝ)),
    w + wulffPolyYSum P ∈ wulffPolyVerts w (P ++ Q)
  | w, [], [] => by simp [wulffPolyVerts, ysum_nil]
  | w, [], t :: Q => by simp [wulffPolyVerts, ysum_nil]
  | w, p :: P, Q => by
    have := gw_verts_mem (w + p.2.2 • wulffPolyDir p.1) P Q
    rw [ysum_cons, ← add_assoc]
    simp only [List.cons_append, wulffPolyVerts, List.mem_cons]
    exact Or.inr this

private theorem gw_foldr_le (a c : ℝ) : ∀ l : List ℝ, a ≤ c → (∀ x ∈ l, x ≤ c) →
    l.foldr max a ≤ c
  | [], ha, _ => ha
  | x :: l, ha, hl => by
    rw [List.foldr_cons]
    exact max_le (hl x (by simp)) (gw_foldr_le a c l ha (fun y hy => hl y (by simp [hy])))

private theorem gw_le_foldr (a : ℝ) : ∀ l : List ℝ, ∀ x ∈ l, x ≤ l.foldr max a
  | [], x, hx => absurd hx (by simp)
  | y :: l, x, hx => by
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (gw_le_foldr a l x hx) (le_max_right _ _)

/-- The support function is `v × d(ψ)` for a vertex `v` maximising `u × d(ψ)` over the vertices. -/
theorem wulff_support_fn_eq (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (ψ : ℝ) (v : ℝ × ℝ)
    (hv : v ∈ wulffPolyVerts w T)
    (hmax : ∀ u ∈ wulffPolyVerts w T,
      wulffPolyCross u (wulffPolyDir ψ) ≤ wulffPolyCross v (wulffPolyDir ψ)) :
    wulffSupportFn w T ψ = wulffPolyCross v (wulffPolyDir ψ) := by
  have hw : w ∈ wulffPolyVerts w T := by cases T <;> simp [wulffPolyVerts]
  apply le_antisymm
  · refine gw_foldr_le _ _ _ (hmax w hw) ?_
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    exact hmax u hu
  · exact gw_le_foldr _ _ _ (List.mem_map_of_mem hv)

private theorem gw_vert_le (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2) (hY : wulffPolyYSum T = 0)
    (u : ℝ × ℝ) (hu : u ∈ wulffPolyVerts w T) (P' Q' : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ)
    (h2 : T = P' ++ t :: Q') :
    wulffPolyCross u (wulffPolyDir t.1) ≤
      wulffPolyCross (w + wulffPolyYSum P') (wulffPolyDir t.1) := by
  obtain ⟨P, Q, h1, rfl⟩ := gw_mem_verts w T u hu
  rw [gw_cross_add_left, gw_cross_add_left]
  linarith [gw_walk_vertex T hA hy hY P Q P' Q' t h1 h2]

/-- **Support function at a facet direction.** For the convex Wulff polygon, `h_W` at the facet
direction `φᵢ` is the support number `γᵢ = wᵢ × dᵢ`, `wᵢ` the start vertex of edge `i`. -/
theorem wulff_support_fn_facet (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2) (hY : wulffPolyYSum T = 0)
    (P Q : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ) (hT : T = P ++ t :: Q) :
    wulffSupportFn w T t.1 = wulffPolyCross (w + wulffPolyYSum P) (wulffPolyDir t.1) := by
  refine wulff_support_fn_eq w T t.1 _ ?_ (fun u hu => gw_vert_le w T hA hy hY u hu P Q t hT)
  rw [hT]; exact gw_verts_mem w P (t :: Q)

/-! ### Energy bookkeeping -/

private theorem gw_len_cons (e : ℝ × ℝ) (L : List (ℝ × ℝ)) (φ : ℝ) :
    wulffWalkLength (e :: L) φ =
      (if wulffPolyDir e.1 = wulffPolyDir φ then e.2 else 0) + wulffWalkLength L φ := by
  simp only [wulffWalkLength, List.map_cons, List.sum_cons]

private theorem gw_len_nonneg (φ : ℝ) : ∀ L : List (ℝ × ℝ), (∀ e ∈ L, 0 ≤ e.2) →
    0 ≤ wulffWalkLength L φ
  | [], _ => by simp [wulffWalkLength]
  | e :: L, h => by
    rw [gw_len_cons]
    refine add_nonneg ?_ (gw_len_nonneg φ L (fun f hf => h f (by simp [hf])))
    split_ifs
    · exact h e (by simp)
    · exact le_refl 0

private theorem gw_energy_nil (w : ℝ × ℝ) (L : List (ℝ × ℝ)) : wulffWalkEnergy w [] L = 0 := by
  simp [wulffWalkEnergy, wulffPolySupport]

private theorem gw_energy_cons (w : ℝ × ℝ) (t : ℝ × ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (L : List (ℝ × ℝ)) :
    wulffWalkEnergy w (t :: T) L = wulffPolyCross w (wulffPolyDir t.1) * wulffWalkLength L t.1 +
      wulffWalkEnergy (w + t.2.2 • wulffPolyDir t.1) T L := by
  simp [wulffWalkEnergy, wulffPolySupport]

private theorem gw_energy_append (A B : List (ℝ × ℝ)) : ∀ (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)),
    wulffWalkEnergy w T (A ++ B) = wulffWalkEnergy w T A + wulffWalkEnergy w T B
  | w, [] => by simp [gw_energy_nil]
  | w, t :: T => by
    rw [gw_energy_cons, gw_energy_cons, gw_energy_cons, gw_energy_append A B _ T]
    simp only [wulffWalkLength, List.map_append, List.sum_append]
    ring

private theorem gw_energy_empty : ∀ (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)), wulffWalkEnergy w T [] = 0
  | w, [] => gw_energy_nil w []
  | w, t :: T => by
    rw [gw_energy_cons, gw_energy_empty _ T]
    simp [wulffWalkLength]

private theorem gw_energy_zero (ψ c : ℝ) : ∀ (w : ℝ × ℝ) (Q : List (ℝ × ℝ × ℝ)),
    (∀ q ∈ Q, wulffPolyDir ψ ≠ wulffPolyDir q.1) → wulffWalkEnergy w Q [(ψ, c)] = 0
  | w, [], _ => gw_energy_nil w _
  | w, q :: Q, h => by
    rw [gw_energy_cons, gw_energy_zero ψ c _ Q (fun r hr => h r (by simp [hr]))]
    simp [wulffWalkLength, h q (by simp)]

private theorem gw_energy_single (ψ c : ℝ) (t : ℝ × ℝ × ℝ) (Q : List (ℝ × ℝ × ℝ))
    (hψ : wulffPolyDir ψ = wulffPolyDir t.1) : ∀ (w : ℝ × ℝ) (P : List (ℝ × ℝ × ℝ)),
    (∀ p ∈ P ++ Q, wulffPolyDir ψ ≠ wulffPolyDir p.1) →
    wulffWalkEnergy w (P ++ t :: Q) [(ψ, c)] =
      c * wulffPolyCross (w + wulffPolyYSum P) (wulffPolyDir t.1)
  | w, [], h => by
    rw [List.nil_append, gw_energy_cons,
      gw_energy_zero ψ c _ Q (fun q hq => h q (by simp [hq])), ysum_nil, add_zero]
    simp [wulffWalkLength, hψ]
    ring
  | w, p :: P, h => by
    rw [List.cons_append, gw_energy_cons,
      gw_energy_single ψ c t Q hψ _ P (fun r hr => h r (List.mem_cons_of_mem _ hr)),
      show w + wulffPolyYSum (p :: P) = w + p.2.2 • wulffPolyDir p.1 + wulffPolyYSum P by
        rw [ysum_cons, add_assoc]]
    simp [wulffWalkLength, h p (by simp)]

private theorem gw_dir_distinct (T : List (ℝ × ℝ × ℝ)) (hA : WulffPolyAngles (T.map Prod.fst))
    (P Q : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ) (hT : T = P ++ t :: Q) :
    ∀ p ∈ P ++ Q, wulffPolyDir t.1 ≠ wulffPolyDir p.1 := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · have := gw_angles_sep T P (t :: Q) hA hT p t hp (by simp)
    exact (gw_dir_ne this.1 (by linarith)).symm
  · have := gw_angles_sep T (P ++ [t]) Q hA (by rw [hT]; simp) t p (by simp) hp
    exact gw_dir_ne this.1 (by linarith)

/-- Energy of one facet-direction edge: `c γᵢ`. -/
private theorem gw_energy_facet (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (P Q : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ)
    (hT : T = P ++ t :: Q) (ψ c : ℝ) (hψ : wulffPolyDir ψ = wulffPolyDir t.1) :
    wulffWalkEnergy w T [(ψ, c)] = c * wulffPolyCross (w + wulffPolyYSum P) (wulffPolyDir t.1) := by
  rw [hT]
  refine gw_energy_single ψ c t Q hψ w P ?_
  rw [hψ]; exact gw_dir_distinct T hA P Q t hT

/-! ### The cone of two consecutive facet directions -/

private theorem gw_bracket (θ : ℝ) : ∀ (t : ℝ × ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)),
    WulffPolyGaps ((t :: T).map Prod.fst) → t.1 ≤ θ →
    θ < wulffPolyLast t.1 (T.map Prod.fst) →
    ∃ P Q a b, t :: T = P ++ a :: b :: Q ∧ a.1 ≤ θ ∧ θ ≤ b.1 ∧ a.1 < b.1 ∧ b.1 - a.1 < π
  | t, [], _, h1, h2 => by
    simp only [List.map_nil, wulffPolyLast] at h2; linarith
  | t, s :: T, hg, h1, h2 => by
    simp only [List.map_cons] at hg
    obtain ⟨⟨hts, hts'⟩, hg'⟩ := hg
    by_cases hs : θ ≤ s.1
    · exact ⟨[], T, t, s, rfl, h1, hs, hts, hts'⟩
    · obtain ⟨P, Q, a, b, hPQ, ha, hb, hab, hab'⟩ :=
        gw_bracket θ s T (by simpa only [List.map_cons] using hg') (le_of_not_ge hs) h2
      exact ⟨t :: P, Q, a, b, by rw [hPQ]; rfl, ha, hb, hab, hab'⟩

private theorem gw_last : ∀ (t : ℝ × ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)),
    ∃ P l, t :: T = P ++ [l] ∧ l.1 = wulffPolyLast t.1 (T.map Prod.fst)
  | t, [] => ⟨[], t, rfl, rfl⟩
  | t, s :: T => by
    obtain ⟨P, l, h, hl⟩ := gw_last s T
    exact ⟨t :: P, l, by rw [h]; rfl, hl⟩

/-- Every direction lies in the cone of two consecutive facet directions `dₐ, d_b` (possibly the
wrap-around pair), with a common vertex `v` of the two facets. -/
private theorem gw_cone (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hY : wulffPolyYSum T = 0) (ψ : ℝ) :
    ∃ (ta tb : ℝ × ℝ × ℝ) (Pa Qa Pb Qb : List (ℝ × ℝ × ℝ)) (v : ℝ × ℝ) (α β : ℝ),
      T = Pa ++ ta :: Qa ∧ T = Pb ++ tb :: Qb ∧ v ∈ wulffPolyVerts w T ∧
      wulffPolyCross v (wulffPolyDir ta.1) =
        wulffPolyCross (w + wulffPolyYSum Pa) (wulffPolyDir ta.1) ∧
      wulffPolyCross v (wulffPolyDir tb.1) =
        wulffPolyCross (w + wulffPolyYSum Pb) (wulffPolyDir tb.1) ∧
      0 ≤ α ∧ 0 ≤ β ∧ wulffPolyDir ψ = α • wulffPolyDir ta.1 + β • wulffPolyDir tb.1 ∧
      0 ≤ wulffPolyCross (wulffPolyDir ta.1) (wulffPolyDir tb.1) := by
  obtain ⟨t0, T0, rfl⟩ : ∃ t0 T0, T = t0 :: T0 := by
    rcases T with _ | ⟨t0, T0⟩
    · exact absurd hA (by simp [WulffPolyAngles])
    · exact ⟨t0, T0, rfl⟩
  have hA' := hA
  simp only [List.map_cons, WulffPolyAngles] at hA'
  obtain ⟨hg, hspan1, hspan2⟩ := hA'
  set θ := toIcoMod two_pi_pos t0.1 ψ with hθ
  have hθmem := toIcoMod_mem_Ico two_pi_pos t0.1 ψ
  rw [← hθ] at hθmem
  have hdirθ : wulffPolyDir θ = wulffPolyDir ψ := by
    rw [hθ, ← self_sub_toIcoDiv_zsmul two_pi_pos t0.1 ψ, zsmul_eq_mul]
    simp only [wulffPolyDir, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
  by_cases hcase : θ < wulffPolyLast t0.1 (T0.map Prod.fst)
  · obtain ⟨P, Q, a, b, hPQ, ha, hb, hab, hab'⟩ :=
      gw_bracket θ t0 T0 (by simpa only [List.map_cons] using hg) hθmem.1 hcase
    obtain ⟨α, β, hα, hβ, hdec⟩ := gw_cone_trig hab hab' ha hb
    refine ⟨a, b, P, b :: Q, P ++ [a], Q, w + wulffPolyYSum (P ++ [a]), α, β, hPQ,
      by rw [hPQ]; simp, ?_, ?_, rfl, hα, hβ, by rw [← hdirθ, hdec], ?_⟩
    · rw [hPQ, show P ++ a :: b :: Q = (P ++ [a]) ++ b :: Q by simp]
      exact gw_verts_mem w _ _
    · rw [ysum_append, ysum_cons, ysum_nil, add_zero, ← add_assoc, gw_cross_self_smul]
    · rw [gw_cross_dir]; exact (sin_pos_of_pos_of_lt_pi (by linarith) hab').le
  · push Not at hcase
    obtain ⟨P, l, hPl, hl⟩ := gw_last t0 T0
    have hgap1 : 0 < t0.1 + 2 * π - l.1 := by rw [hl]; linarith
    have hgap2 : t0.1 + 2 * π - l.1 < π := by rw [hl]; linarith
    obtain ⟨α, β, hα, hβ, hdec⟩ :=
      gw_cone_trig (a := l.1) (b := t0.1 + 2 * π) (θ := θ) (by linarith) (by linarith)
        (by rw [hl]; exact hcase) hθmem.2.le
    have hd0 : wulffPolyDir (t0.1 + 2 * π) = wulffPolyDir t0.1 := by
      simp only [wulffPolyDir, cos_add_two_pi, sin_add_two_pi]
    refine ⟨l, t0, P, [], [], T0, w, α, β, hPl, rfl, ?_, ?_, ?_, hα, hβ, ?_, ?_⟩
    · cases T0 <;> simp [wulffPolyVerts]
    · have hsum : wulffPolyYSum P + l.2.2 • wulffPolyDir l.1 = 0 := by
        rw [← hY, hPl, ysum_append, ysum_cons, ysum_nil, add_zero]
      have hw : w = w + wulffPolyYSum P + l.2.2 • wulffPolyDir l.1 := by
        rw [add_assoc, hsum, add_zero]
      conv_lhs => rw [hw]
      rw [gw_cross_self_smul]
    · rw [ysum_nil, add_zero]
    · rw [← hdirθ, hdec, hd0]
    · rw [← hd0, gw_cross_dir]; exact (sin_pos_of_pos_of_lt_pi hgap1 hgap2).le

/-! ### Edge splitting -/

/-- **Facet reduction of a walk.** Each edge `ℓ (cos ψ, sin ψ)` is replaced by the two-edge path
`αℓ dₐ, βℓ d_b` in the neighbouring facet directions. The new walk has edges only in the facet
directions, the same edge sum, no smaller shoelace sum (from any start point), and its facet
energy equals the anisotropic energy `∑ ℓₖ h_W(n(ψₖ))` of the original walk. -/
theorem wulff_walk_facet_reduction (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) :
    ∀ (L : List (ℝ × ℝ)) (v : ℝ × ℝ), (∀ e ∈ L, 0 ≤ e.2) →
      ∃ L' : List (ℝ × ℝ), (∀ e ∈ L', ∃ t ∈ T, e.1 = t.1) ∧ (∀ e ∈ L', 0 ≤ e.2) ∧
        wulffWalkSum L' = wulffWalkSum L ∧
        wulffPolyShoelace v (wulffWalkEdges L) ≤ wulffPolyShoelace v (wulffWalkEdges L') ∧
        wulffWalkEnergy w T L' = wulffWalkCrystEnergy w T L
  | [], v, _ => ⟨[], by simp, by simp, rfl, le_rfl, by
      rw [gw_energy_empty]; simp [wulffWalkCrystEnergy]⟩
  | e :: L, v, hL => by
    obtain ⟨ta, tb, Pa, Qa, Pb, Qb, u, α, β, hTa, hTb, hu, hua, hub, hα, hβ, hdec, hcr⟩ :=
      gw_cone w T hA hY e.1
    have he : 0 ≤ e.2 := hL e (by simp)
    obtain ⟨L1, hdir1, hnn1, hsum1, hsh1, hen1⟩ :=
      wulff_walk_facet_reduction w T hA hy hY L (v + wulffWalkVec e)
        (fun f hf => hL f (List.mem_cons_of_mem _ hf))
    set r1 : ℝ × ℝ := (ta.1, α * e.2)
    set r2 : ℝ × ℝ := (tb.1, β * e.2)
    have hvec : wulffWalkVec r1 + wulffWalkVec r2 = wulffWalkVec e := by
      simp only [wulffWalkVec, r1, r2]
      rw [hdec, smul_add, smul_smul, smul_smul, mul_comm α, mul_comm β]
    have hsupp : wulffSupportFn w T e.1 = wulffPolyCross u (wulffPolyDir e.1) := by
      refine wulff_support_fn_eq w T e.1 u hu (fun x hx => ?_)
      rw [hdec, gw_cross_comb, gw_cross_comb, hua, hub]
      have h1 := gw_vert_le w T hA hy hY x hx Pa Qa ta hTa
      have h2 := gw_vert_le w T hA hy hY x hx Pb Qb tb hTb
      nlinarith [mul_le_mul_of_nonneg_left h1 hα, mul_le_mul_of_nonneg_left h2 hβ]
    refine ⟨r1 :: r2 :: L1, ?_, ?_, ?_, ?_, ?_⟩
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact ⟨ta, by rw [hTa]; simp, rfl⟩
      rcases List.mem_cons.mp hf with rfl | hf
      · exact ⟨tb, by rw [hTb]; simp, rfl⟩
      exact hdir1 f hf
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact mul_nonneg hα he
      rcases List.mem_cons.mp hf with rfl | hf
      · exact mul_nonneg hβ he
      exact hnn1 f hf
    · simp only [wulffWalkSum, wulffWalkEdges, List.map_cons, List.sum_cons] at hsum1 ⊢
      rw [hsum1, ← add_assoc, hvec]
    · have hE : ∀ (x : ℝ × ℝ) (M : List (ℝ × ℝ)),
          wulffWalkEdges (x :: M) = wulffWalkVec x :: wulffWalkEdges M := fun _ _ => rfl
      rw [hE, hE, hE, wulffPolyShoelace, wulffPolyShoelace, wulffPolyShoelace,
        add_assoc v (wulffWalkVec r1) (wulffWalkVec r2), hvec]
      have hsplit := gw_shoelace_split v (wulffWalkVec r1) (wulffWalkVec r2)
      rw [hvec] at hsplit
      have hpos : 0 ≤ wulffPolyCross (wulffWalkVec r1) (wulffWalkVec r2) := by
        simp only [wulffWalkVec, r1, r2]
        rw [gw_cross_smul]
        exact mul_nonneg (mul_nonneg (mul_nonneg hα he) (mul_nonneg hβ he)) hcr
      linarith
    · rw [show r1 :: r2 :: L1 = [r1] ++ ([r2] ++ L1) from rfl, gw_energy_append,
        gw_energy_append, hen1, gw_energy_facet w T hA Pa Qa ta hTa r1.1 r1.2 rfl,
        gw_energy_facet w T hA Pb Qb tb hTb r2.1 r2.2 rfl, ← hua, ← hub]
      simp only [wulffWalkCrystEnergy, List.map_cons, List.sum_cons, r1, r2]
      rw [hsupp, hdec, gw_cross_comb]
      ring

/-! ### Main theorems -/

private theorem gw_support_map (f : ℝ × ℝ × ℝ → ℝ) : ∀ (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)),
    wulffPolySupport w (T.map fun t => (t.1, f t, t.2.2)) = wulffPolySupport w T
  | _, [] => rfl
  | w, t :: T => by
    simp only [List.map_cons, wulffPolySupport]
    rw [gw_support_map f _ T]

/-- Data for applying `wulff_walk_energy_sq` to the reduced walk `L'`. -/
private theorem gw_reduced (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (L' : List (ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hdir : ∀ e ∈ L', ∃ t ∈ T, e.1 = t.1) :
    let T' := T.map fun t => (t.1, wulffWalkLength L' t.1, t.2.2)
    WulffPolyAngles (T'.map Prod.fst) ∧ (∀ e ∈ L', ∃ t ∈ T', wulffPolyDir e.1 = wulffPolyDir t.1) ∧
      (∀ t ∈ T', wulffWalkLength L' t.1 = t.2.1) ∧ wulffPolyYSum T' = wulffPolyYSum T ∧
      wulffPolyEdgesY T' = wulffPolyEdgesY T ∧ wulffWalkEnergy w T' L' = wulffWalkEnergy w T L' := by
  intro T'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [T', List.map_map]; exact hA
  · intro e he
    obtain ⟨t, ht, het⟩ := hdir e he
    exact ⟨_, List.mem_map_of_mem ht, by rw [het]⟩
  · intro t ht
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp ht
    rfl
  · simp only [T', wulffPolyYSum, List.map_map]; rfl
  · simp only [T', wulffPolyEdgesY, List.map_map]; rfl
  · simp only [T', wulffWalkEnergy, gw_support_map, List.map_map]; rfl

/-- **Wulff inequality for closed walks with arbitrary edge directions.**
`(2A(L)) (2A(W)) ≤ E(L)²`, with `E(L) = ∑ ℓₖ h_W(n(ψₖ))` and `h_W` the support function of the
convex Wulff polygon. -/
theorem wulff_general_walk_energy_sq (v v' w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (L : List (ℝ × ℝ)) (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace v' (wulffPolyEdgesY T))
    (hL : ∀ e ∈ L, 0 ≤ e.2) (hclosed : wulffWalkSum L = 0) :
    wulffPolyShoelace v (wulffWalkEdges L) * wulffPolyShoelace v' (wulffPolyEdgesY T) ≤
      wulffWalkCrystEnergy w T L ^ 2 := by
  obtain ⟨L', hdir, hnn, hsum, hsh, hen⟩ := wulff_walk_facet_reduction w T hA hy hY L v hL
  obtain ⟨hA', hdir', hlen', hY', hEY, hE'⟩ := gw_reduced w T L' hA hdir
  have h := wulff_walk_energy_sq v v' w _ L' hA' hnn hdir' hlen' (hsum.trans hclosed)
    (hY'.trans hY) (by rw [hEY]; exact hW)
  rw [hEY, hE', hen] at h
  exact le_trans (mul_le_mul_of_nonneg_right hsh hW.le) h

private theorem gw_energy_nonneg (L : List (ℝ × ℝ)) (hL : ∀ e ∈ L, 0 ≤ e.2) :
    ∀ (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)), (∀ g ∈ wulffPolySupport w T, 0 ≤ g) →
      0 ≤ wulffWalkEnergy w T L
  | w, [], _ => (gw_energy_nil w L).ge
  | w, t :: T, hγ => by
    rw [gw_energy_cons]
    exact add_nonneg (mul_nonneg (hγ _ (by simp [wulffPolySupport])) (gw_len_nonneg _ L hL))
      (gw_energy_nonneg L hL _ T (fun g hg => hγ g (by simp [wulffPolySupport, hg])))

/-- **Wulff minimality among closed walks with arbitrary edge directions.** A closed walk with the
area of the convex Wulff polygon `W` has anisotropic energy `∑ ℓₖ h_W(n(ψₖ))` at least the energy of
`W`, provided the support numbers of `W` are nonnegative. -/
theorem wulff_general_walk_minimizes (v v' w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (L : List (ℝ × ℝ)) (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace v' (wulffPolyEdgesY T))
    (hL : ∀ e ∈ L, 0 ≤ e.2) (hclosed : wulffWalkSum L = 0)
    (hArea : wulffPolyShoelace v (wulffWalkEdges L) = wulffPolyShoelace v' (wulffPolyEdgesY T))
    (hγ : ∀ g ∈ wulffPolySupport w T, 0 ≤ g) :
    wulffPolyEnergy w (wulffPolyDiagY T) ≤ wulffWalkCrystEnergy w T L := by
  have hsq := wulff_general_walk_energy_sq v v' w T L hA hy hY hW hL hclosed
  obtain ⟨L', -, hnn, -, -, hen⟩ := wulff_walk_facet_reduction w T hA hy hY L v hL
  have hE0 : 0 ≤ wulffWalkCrystEnergy w T L := hen ▸ gw_energy_nonneg L' hnn w T hγ
  have hYd : wulffPolyXSum (wulffPolyDiagY T) = 0 := (xsum_diagY T).trans hY
  have hEW : wulffPolyEnergy w (wulffPolyDiagY T) = wulffPolyShoelace v' (wulffPolyEdgesY T) := by
    rw [energy_eq, hYd, swap_diagY, edgesY_eq, wulffPolyShoelace_eq_mixed v' _ hYd, diagX_diagY]
    simp [wulffPolyCross]
  rw [hEW]
  rw [hArea] at hsq
  nlinarith

/-- **Consistency with the facet energy.** For a walk whose edges point in facet directions, the
anisotropic energy `∑ ℓₖ h_W(n(ψₖ))` equals the facet energy `∑ γᵢ (total length in dᵢ)`. -/
theorem wulff_walk_cryst_energy_facet (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2) (hY : wulffPolyYSum T = 0) :
    ∀ L : List (ℝ × ℝ), (∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1) →
      wulffWalkCrystEnergy w T L = wulffWalkEnergy w T L
  | [], _ => by rw [gw_energy_empty]; simp [wulffWalkCrystEnergy]
  | e :: L, hdir => by
    obtain ⟨t, ht, het⟩ := hdir e (by simp)
    obtain ⟨P, Q, hT⟩ := List.append_of_mem ht
    have ih := wulff_walk_cryst_energy_facet w T hA hy hY L
      (fun f hf => hdir f (List.mem_cons_of_mem _ hf))
    have hs : wulffSupportFn w T e.1 = wulffSupportFn w T t.1 := by
      simp only [wulffSupportFn, het]
    have hcons : wulffWalkCrystEnergy w T (e :: L) =
        e.2 * wulffSupportFn w T e.1 + wulffWalkCrystEnergy w T L := by
      simp [wulffWalkCrystEnergy]
    rw [hcons, ih, show e :: L = [(e.1, e.2)] ++ L from rfl, gw_energy_append,
      gw_energy_facet w T hA P Q t hT e.1 e.2 het, hs, wulff_support_fn_facet w T hA hy hY P Q t hT]

end Coelestis.Surface
