import Coelestis.Surface.WulffRunFreeStability

/-!
# SF-09 · The circumscribed facet polygon of a facet walk

**Theory.** Planar crystalline Wulff construction, as in `Surface.WulffRunFreeStability`: an
admissible facet list `T` with angles `φᵢ`, a closed walk `L = [(ψₖ, ℓₖ)]` with `ℓₖ ≥ 0`, edges in
the facet directions and per-direction lengths `xᵢ`; `S(L)` its shoelace sum, `Q(x)` that of its
convex rearrangement `R(L)`, `δ = Q(x) − S(L) ≥ 0` (`wulff_walk_area_le`). `K` is the convex hull of the vertices
of `L` and `Hᵢ = h_K(φᵢ)` its support numbers in the facet directions.

**Results.**
* `wulff_walk_circumscribed_facet_polygon`: if `S(L) ≠ 0`, there is a convex closed polygon `P_H` on
  the facet angles of `T`, with lengths `zᵢ ≥ 0` and positive area, such that
  `conv(vertices of P_H) = {q : q × dᵢ ≤ Hᵢ for all i}` (the polygon cut out by the facet lines
  supporting `K`), `K ⊆ P_H`, `h_{P_H}(φᵢ) = Hᵢ`, `Q(z) = 2|P_H| ≥ 2|K|` with `|K|` the Lebesgue
  measure, `Q(z)` equals the diagonal mixed form, and the mixed form `B(x, z)` equals the energy
  `E_K(L) = ∑ ℓₖ h_K(ψₖ)` of the walk against its own vertex hull.
* `wulff_walk_circumscribed_stability`: for fixed admissible angles and lengths `x` there is `c > 0`
  (depending only on the angles and `x`) such that every closed facet walk with lengths `x` and
  `S(L) > 0` has a circumscribed facet polygon as above with
  `c ∑ᵢ (Q(x) zᵢ − B(x,z) xᵢ)² ≤ Q(x) ((S + |T| δ / 2)² − Q(z) Q(x))`.
  Hence `z` is close to the ray of `x` as soon as `Q(z) ≥ S(L) − f` with `f` small: the right side
  is then at most `Q(x) ((S + |T|δ/2)² − (S − f)(S + δ))`.
* `wulff_walk_circumscribed_near_rearrangement` (Hausdorff form): with `λ = B(x,z)/Q(x)` and
  `η = ∑ᵢ |zᵢ − λ xᵢ|`, there is `C > 0` depending only on `T` with
  `C η² ≤ (S + |T|δ/2)² − Q(z) Q(x)`, and `P_H` is within Hausdorff distance `η` (sup norm) of the
  translate `c + λ R(L)` (`wulff_poly_hull_lipschitz`).

**Assumptions.** Those of `wulff_walk_area_le` and `S(L) ≠ 0` (resp. `S(L) > 0`). For `S(L) = 0` the vertices
may lie on one line, `K` has empty interior and the half-plane polygon may be degenerate; the
nonvanishing is used only to find a point strictly inside every supporting half-plane.

**Not covered.** The hull area floor `2|K| ≥ S(L) − f(δ)` uniformly in the number of edges (step 1 of
the round-20 plan), hence neither the closeness of `K` to `P_H` nor the run-free hull stability.

**Proof sketch.** Let `c` be the mean of the vertices. Each `c × dᵢ < Hᵢ`: otherwise every vertex lies
on the line `u × dᵢ = Hᵢ`, every edge is parallel to `dᵢ`, and the shoelace sum is
`Hᵢ ⟨∑ edges, dᵢ⟩ = 0`. With the positive tensions `γᵢ = Hᵢ − c × dᵢ`, `wulff_tension_convexHull`
(`wulff_tension_convexHull`) gives a polygon whose vertex hull is `{p : p × dᵢ ≤ γᵢ}`; translating by
`c` gives `P_H`. Its support numbers equal `Hᵢ` because `K ⊆ P_H ⊆ {q × dᵢ ≤ Hᵢ}`. Since every edge
direction of `L` is a facet direction, `E_K(L) = E_{P_H}(L)`, which equals the facet energy
`∑ hᵢ xᵢ` of `P_H` (`wulff_halfplanes_eq_convexHull` and the helpers `wulff_walk_set_energy_eq`,
`wulff_walk_cryst_energy_facet`) and so `B(x, z)` (`wulffPolyEnergy_eq_mixed`). The area bound is
`wulff_polygon_volume_le` with monotonicity of the measure. For the stability form apply `wulff_polygon_minkowski_stability` with reference lengths `x`
to the list `(φᵢ, zᵢ, xᵢ)`, use symmetry of `B` on closed vectors and `wulff_walk_hull_energy_gap_facets` for
`S ≤ B ≤ S + |T| δ / 2`; the Hausdorff form adds Cauchy–Schwarz and `wulff_poly_hull_lipschitz` with first vertices
`λ v'` and `v'`, then translates by `c = w − λ v'`.

Catalogue: SF-09.
-/

set_option autoImplicit false

open Real
open scoped Pointwise

namespace Coelestis.Surface

open Set

/-! ### Helpers -/

private theorem wcf_head (w : ℝ × ℝ) (L : List (ℝ × ℝ)) : w ∈ wulffWalkVerts w L := by
  cases L <;> simp [wulffWalkVerts]

private theorem wcf_support_congr (K : Set (ℝ × ℝ)) (a b : ℝ)
    (h : wulffPolyDir a = wulffPolyDir b) : wulffSetSupport K a = wulffSetSupport K b := by
  unfold wulffSetSupport
  rw [h]

private theorem wcf_cross_cont (d : ℝ × ℝ) : Continuous fun p : ℝ × ℝ => wulffPolyCross p d := by
  show Continuous fun p : ℝ × ℝ => p.1 * d.2 - p.2 * d.1
  exact (continuous_fst.mul continuous_const).sub (continuous_snd.mul continuous_const)

private theorem wcf_cross_sum (d : ℝ × ℝ) : ∀ V : List (ℝ × ℝ),
    wulffPolyCross V.sum d = (V.map fun u => wulffPolyCross u d).sum
  | [] => by simp [wulffPolyCross]
  | u :: V => by
    rw [List.sum_cons, List.map_cons, List.sum_cons, ← wcf_cross_sum d V]
    simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add]
    ring

private theorem wcf_cross_smul (a : ℝ) (p d : ℝ × ℝ) :
    wulffPolyCross (a • p) d = a * wulffPolyCross p d := by
  simp only [wulffPolyCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- If the values `f u ≤ H` have sum at least `|V| H`, they all equal `H`. -/
private theorem wcf_all_eq (f : ℝ × ℝ → ℝ) (H : ℝ) : ∀ V : List (ℝ × ℝ),
    (∀ u ∈ V, f u ≤ H) → (V.length : ℝ) * H ≤ (V.map f).sum → ∀ u ∈ V, f u = H
  | [], _, _ => by simp
  | a :: V, hle, hsum => by
    have ha := hle a List.mem_cons_self
    have hV : ∀ u ∈ V, f u ≤ H := fun u hu => hle u (List.mem_cons_of_mem _ hu)
    have hVs := List.sum_le_length_nsmul (V.map f) H (by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
      exact hV u hu)
    rw [List.length_map, nsmul_eq_mul] at hVs
    rw [List.length_cons, List.map_cons, List.sum_cons] at hsum
    push_cast at hsum
    have hfa : f a = H := by linarith
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact hfa
    · exact wcf_all_eq f H V hV (by linarith) u hu

/-- If all vertices of a walk lie on one line `u × d(φ) = h`, its shoelace sum is
`h ⟨∑ edges, d(φ)⟩`. -/
private theorem wcf_collinear (φ h : ℝ) : ∀ (L : List (ℝ × ℝ)) (v : ℝ × ℝ),
    (∀ u ∈ wulffWalkVerts v L, wulffPolyCross u (wulffPolyDir φ) = h) →
    wulffPolyShoelace v (wulffWalkEdges L) =
      h * ((wulffWalkSum L).1 * cos φ + (wulffWalkSum L).2 * sin φ)
  | [], v, _ => by simp [wulffPolyShoelace, wulffWalkEdges, wulffWalkSum]
  | e :: L, v, hu => by
    have hv : wulffPolyCross v (wulffPolyDir φ) = h := hu v (by simp [wulffWalkVerts])
    have hv' : wulffPolyCross (v + wulffWalkVec e) (wulffPolyDir φ) = h :=
      hu _ (by simp only [wulffWalkVerts, List.mem_cons]; exact Or.inr (wcf_head _ _))
    have ih := wcf_collinear φ h L (v + wulffWalkVec e)
      (fun u hu' => hu u (by simp only [wulffWalkVerts, List.mem_cons]; exact Or.inr hu'))
    have hs : wulffWalkSum (e :: L) = wulffWalkVec e + wulffWalkSum L := by
      simp [wulffWalkSum, wulffWalkEdges]
    rw [hs, show wulffWalkEdges (e :: L) = wulffWalkVec e :: wulffWalkEdges L from rfl,
      wulffPolyShoelace, ih]
    set a := wulffWalkVec e
    set s := wulffWalkSum L
    simp only [wulffPolyCross, wulffPolyDir, Prod.fst_add, Prod.snd_add] at hv hv' ⊢
    linear_combination (a.1 * cos φ + a.2 * sin φ) * hv -
      (v.1 * cos φ + v.2 * sin φ) * (hv' - hv) - (v.1 * a.2 - v.2 * a.1) * sin_sq_add_cos_sq φ

private theorem wcf_verts_map (g : ℝ × ℝ × ℝ → ℝ) : ∀ (K : List (ℝ × ℝ × ℝ)) (w : ℝ × ℝ),
    wulffPolyVerts w (K.map fun k => (k.1, g k, k.2.2)) = wulffPolyVerts w K
  | [], _ => rfl
  | k :: K, w => by
    simp only [List.map_cons, wulffPolyVerts]
    rw [wcf_verts_map g K]

private theorem wcf_ysum_map (g : ℝ × ℝ × ℝ → ℝ) (K : List (ℝ × ℝ × ℝ)) :
    wulffPolyYSum (K.map fun k => (k.1, g k, k.2.2)) = wulffPolyYSum K := by
  simp [wulffPolyYSum, List.map_map, Function.comp_def]

private theorem wcf_edgesY_map (g : ℝ × ℝ × ℝ → ℝ) (K : List (ℝ × ℝ × ℝ)) :
    wulffPolyEdgesY (K.map fun k => (k.1, g k, k.2.2)) = wulffPolyEdgesY K := by
  simp [wulffPolyEdgesY, List.map_map, Function.comp_def]

private theorem wcf_xsum_congr (A B : List (ℝ × ℝ × ℝ))
    (h : A.map (fun t => (t.1, t.2.1)) = B.map (fun t => (t.1, t.2.1))) :
    wulffPolyXSum A = wulffPolyXSum B := by
  have e : A.map (fun t => t.2.1 • wulffPolyDir t.1) = B.map (fun t => t.2.1 • wulffPolyDir t.1) := by
    have := congrArg (List.map (fun p : ℝ × ℝ => p.2 • wulffPolyDir p.1)) h
    simpa [List.map_map, Function.comp_def] using this
  simp only [wulffPolyXSum, e]

/-- `B(x, y) − B(y, x) = (∑ xᵢdᵢ) × (∑ yᵢdᵢ)`; in particular `B` is symmetric on closed vectors. -/
private theorem wcf_mixed_swap : ∀ U : List (ℝ × ℝ × ℝ),
    wulffPolyMixed U - wulffPolyMixed (wulffPolySwap U) =
      wulffPolyCross (wulffPolyXSum U) (wulffPolyYSum U)
  | [] => by simp [wulffPolyMixed, wulffPolySwap, wulffPolyXSum, wulffPolyYSum, wulffPolyCross]
  | t :: U => by
    have ih := wcf_mixed_swap U
    have hy : wulffPolyYSum (wulffPolySwap U) = wulffPolyXSum U := by
      simp [wulffPolyXSum, wulffPolyYSum, wulffPolySwap, List.map_map, Function.comp_def]
    have hsw : wulffPolySwap (t :: U) = (t.1, t.2.2, t.2.1) :: wulffPolySwap U := rfl
    have hX : wulffPolyXSum (t :: U) = t.2.1 • wulffPolyDir t.1 + wulffPolyXSum U := by
      simp [wulffPolyXSum]
    have hY : wulffPolyYSum (t :: U) = t.2.2 • wulffPolyDir t.1 + wulffPolyYSum U := by
      simp [wulffPolyYSum]
    rw [hsw, wulffPolyMixed, wulffPolyMixed, hX, hY, hy]
    simp only [wulffPolyCross, wulffPolyDir, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] at ih ⊢
    linear_combination ih

/-! ### The circumscribed facet polygon -/

/-- **Circumscribed facet polygon of a walk.** Under the hypotheses of `wulff_walk_area_le` and `S(L) ≠ 0`, let
`K` be the convex hull of the vertices of `L`. There is a convex closed polygon on the facet angles of
`T` (entries `(φᵢ, xᵢ, zᵢ)`, `zᵢ ≥ 0`, positive area) whose vertex hull is the half-plane intersection
`{q : q × dᵢ ≤ h_K(φᵢ)}`, which contains `K`, has the support numbers `h_K(φᵢ)`, satisfies
`2|K| ≤ Q(z)` (Lebesgue measure) and `Q(z) = ∑_{i<j} zᵢzⱼ(dᵢ×dⱼ)`, and whose mixed form with the
walk's lengths is the energy of the walk against its own vertex hull: `B(x, z) = E_K(L)`. -/
theorem wulff_walk_circumscribed_facet_polygon (v : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (L : List (ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hL : ∀ e ∈ L, 0 ≤ e.2)
    (hdir : ∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1)
    (hlen : ∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) (hclosed : wulffWalkSum L = 0)
    (hS : wulffPolyShoelace v (wulffWalkEdges L) ≠ 0) :
    ∃ (w : ℝ × ℝ) (Z : List (ℝ × ℝ × ℝ)),
      Z.map (fun t => (t.1, t.2.1)) = T.map (fun t => (t.1, t.2.1)) ∧
      (∀ t ∈ Z, 0 ≤ t.2.2) ∧ wulffPolyYSum Z = 0 ∧
      0 < wulffPolyShoelace w (wulffPolyEdgesY Z) ∧
      convexHull ℝ {u | u ∈ wulffPolyVerts w Z} =
        {q | ∀ t ∈ T, wulffPolyCross q (wulffPolyDir t.1) ≤
          wulffSetSupport (convexHull ℝ {u | u ∈ wulffWalkVerts v L}) t.1} ∧
      convexHull ℝ {u | u ∈ wulffWalkVerts v L} ⊆ convexHull ℝ {u | u ∈ wulffPolyVerts w Z} ∧
      (∀ t ∈ T, wulffSetSupport (convexHull ℝ {u | u ∈ wulffPolyVerts w Z}) t.1 =
        wulffSetSupport (convexHull ℝ {u | u ∈ wulffWalkVerts v L}) t.1) ∧
      2 * (MeasureTheory.volume (convexHull ℝ {u | u ∈ wulffWalkVerts v L})).toReal ≤
        wulffPolyShoelace w (wulffPolyEdgesY Z) ∧
      wulffPolyShoelace w (wulffPolyEdgesY Z) = wulffPolyMixed (wulffPolyDiagY Z) ∧
      wulffPolyMixed Z = wulffWalkSetEnergy (convexHull ℝ {u | u ∈ wulffWalkVerts v L}) L := by
  -- the vertex hull and its support function
  have hKc : IsCompact (convexHull ℝ {u | u ∈ wulffWalkVerts v L}) :=
    (List.finite_toSet (wulffWalkVerts v L)).isCompact_convexHull ℝ
  set V := wulffWalkVerts v L with hVdef
  set K := convexHull ℝ {u | u ∈ V} with hKdef
  have hbdd : ∀ ψ : ℝ, BddAbove ((fun p => wulffPolyCross p (wulffPolyDir ψ)) '' K) :=
    fun ψ => (hKc.image (wcf_cross_cont _)).bddAbove
  have hvV : v ∈ V := wcf_head v L
  have hvK : v ∈ K := subset_convexHull ℝ _ (show v ∈ V from hvV)
  have hqK : ∀ q ∈ K, ∀ ψ, wulffPolyCross q (wulffPolyDir ψ) ≤ wulffSetSupport K ψ :=
    fun q hq ψ => le_csSup (hbdd ψ) ⟨q, hq, rfl⟩
  have huK : ∀ u ∈ V, ∀ ψ, wulffPolyCross u (wulffPolyDir ψ) ≤ wulffSetSupport K ψ :=
    fun u hu ψ => hqK u (subset_convexHull ℝ _ hu) ψ
  -- an interior point: the mean of the vertices
  set n : ℝ := (V.length : ℝ) with hndef
  have hn : 0 < n := by
    show (0 : ℝ) < (V.length : ℝ)
    exact_mod_cast List.length_pos_of_mem hvV
  set c : ℝ × ℝ := n⁻¹ • V.sum with hcdef
  have hc : ∀ ψ, wulffPolyCross c (wulffPolyDir ψ) < wulffSetSupport K ψ := by
    intro ψ
    by_contra hle
    push Not at hle
    have hmean : wulffPolyCross c (wulffPolyDir ψ) =
        n⁻¹ * (V.map fun u => wulffPolyCross u (wulffPolyDir ψ)).sum := by
      rw [hcdef, wcf_cross_smul, wcf_cross_sum]
    rw [hmean] at hle
    have hsum : n * wulffSetSupport K ψ ≤ (V.map fun u => wulffPolyCross u (wulffPolyDir ψ)).sum := by
      have := mul_le_mul_of_nonneg_left hle hn.le
      rwa [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] at this
    have hall := wcf_all_eq (fun u => wulffPolyCross u (wulffPolyDir ψ)) (wulffSetSupport K ψ) V
      (fun u hu => huK u hu ψ) hsum
    have h0 := wcf_collinear ψ (wulffSetSupport K ψ) L v hall
    rw [hclosed] at h0
    simp at h0
    exact hS h0
  -- the prescribed tensions and the Wulff polygon of `wulff_tension_convexHull`
  set G : List (ℝ × ℝ) := T.map fun t => (t.1, wulffSetSupport K t.1 - wulffPolyCross c (wulffPolyDir t.1))
    with hGdef
  have hGf : G.map Prod.fst = T.map Prod.fst := by
    simp [hGdef, List.map_map, Function.comp_def]
  have hAG : WulffPolyAngles (G.map Prod.fst) := by rw [hGf]; exact hA
  have hγ : ∀ g ∈ G, 0 < g.2 := by
    intro g hg
    rw [hGdef] at hg
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 hg
    show 0 < wulffSetSupport K t.1 - wulffPolyCross c (wulffPolyDir t.1)
    linarith [hc t.1]
  obtain ⟨w, Kp, hKG, hz, hYK, hpos, hset, -⟩ := wulff_tension_convexHull G hAG hγ
  have hKf : Kp.map Prod.fst = T.map Prod.fst := by
    have := congrArg (List.map Prod.fst) hKG
    simpa [hGdef, List.map_map, Function.comp_def] using this
  -- the polygon with the walk's lengths in the first slot
  set Z : List (ℝ × ℝ × ℝ) := Kp.map fun k => (k.1, wulffWalkLength L k.1, k.2.2) with hZdef
  have hZx : Z.map (fun t => (t.1, t.2.1)) = T.map (fun t => (t.1, t.2.1)) := by
    have e1 : Z.map (fun t => (t.1, t.2.1)) =
        (Kp.map Prod.fst).map (fun a => (a, wulffWalkLength L a)) := by
      simp [hZdef, List.map_map, Function.comp_def]
    rw [e1, hKf, List.map_map]
    apply List.map_congr_left
    intro t ht
    simp [Function.comp, hlen t ht]
  have hZf : Z.map Prod.fst = T.map Prod.fst := by
    have := congrArg (List.map Prod.fst) hZx
    simpa [List.map_map, Function.comp_def] using this
  have hAZ : WulffPolyAngles (Z.map Prod.fst) := by rw [hZf]; exact hA
  have hzZ : ∀ t ∈ Z, 0 ≤ t.2.2 := by
    intro t ht
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ht
    exact hz k hk
  have hYZ : wulffPolyYSum Z = 0 := by rw [hZdef, wcf_ysum_map]; exact hYK
  have hXT : wulffPolyXSum T = 0 := (wulff_walk_area_le v v T L hA hL hdir hlen hclosed).1
  have hXZ : wulffPolyXSum Z = 0 := by rw [wcf_xsum_congr Z T hZx]; exact hXT
  have hdirZ : ∀ e ∈ L, ∃ t ∈ Z, wulffPolyDir e.1 = wulffPolyDir t.1 := by
    intro e he
    obtain ⟨t, ht, hdt⟩ := hdir e he
    have : t.1 ∈ Z.map Prod.fst := by rw [hZf]; exact List.mem_map.2 ⟨t, ht, rfl⟩
    obtain ⟨t', ht', ht'e⟩ := List.mem_map.1 this
    exact ⟨t', ht', by rw [hdt, ht'e]⟩
  -- translate by `c`
  set w' := w + c with hw'def
  have hhull : convexHull ℝ {u | u ∈ wulffPolyVerts w' Z} = c +ᵥ wulffTensionSet G := by
    rw [hset, ← wcf_verts_map (fun k => wulffWalkLength L k.1) Kp w, ← hZdef,
      wrb_hull_poly_vadd w', wrb_hull_poly_vadd w, vadd_vadd, hw'def, add_comm]
  set PH := convexHull ℝ {u | u ∈ wulffPolyVerts w' Z} with hPHdef
  have hPH : PH = {q | ∀ t ∈ T, wulffPolyCross q (wulffPolyDir t.1) ≤ wulffSetSupport K t.1} := by
    rw [hhull]
    ext q
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    simp only [wulffTensionSet, Set.mem_ofPred_eq, hGdef, List.forall_mem_map, vadd_eq_add]
    constructor
    · intro h t ht
      have := h t ht
      simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] at this ⊢
      linarith
    · intro h t ht
      have := h t ht
      simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] at this ⊢
      linarith
  have hKsub : K ⊆ PH := by
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro u hu
    rw [hPH]
    exact fun t _ => huK u hu t.1
  have hPHle : ∀ q ∈ PH, ∀ t ∈ T, wulffPolyCross q (wulffPolyDir t.1) ≤ wulffSetSupport K t.1 := by
    intro q hq
    rw [hPH] at hq
    exact hq
  have hsupp : ∀ t ∈ T, wulffSetSupport PH t.1 = wulffSetSupport K t.1 := by
    intro t ht
    apply le_antisymm
    · show sSup ((fun p => wulffPolyCross p (wulffPolyDir t.1)) '' PH) ≤ wulffSetSupport K t.1
      refine csSup_le ⟨_, ⟨v, hKsub hvK, rfl⟩⟩ ?_
      rintro _ ⟨q, hq, rfl⟩
      exact hPHle q hq t ht
    · show sSup _ ≤ sSup _
      refine csSup_le_csSup ⟨wulffSetSupport K t.1, ?_⟩ ⟨_, ⟨v, hvK, rfl⟩⟩ (Set.image_mono hKsub)
      rintro _ ⟨q, hq, rfl⟩
      exact hPHle q hq t ht
  -- area
  have hposZ : 0 < wulffPolyShoelace w' (wulffPolyEdgesY Z) := by
    rw [hw'def, wrb_sh_shift, hZdef, wcf_edgesY_map]
    have hs : (wulffPolyEdgesY Kp).sum = wulffPolyYSum Kp := rfl
    rw [hs, hYK]
    simpa [wulffPolyCross] using hpos
  have hvol : 2 * (MeasureTheory.volume K).toReal ≤ wulffPolyShoelace w' (wulffPolyEdgesY Z) := by
    have h1 : MeasureTheory.volume K ≤ MeasureTheory.volume PH := MeasureTheory.measure_mono hKsub
    have h2 := wulff_polygon_volume_le w' Z hAZ hzZ hYZ hposZ
    have h3 := ENNReal.toReal_le_of_le_ofReal (by linarith) (h1.trans h2)
    linarith
  have hQz : wulffPolyShoelace w' (wulffPolyEdgesY Z) = wulffPolyMixed (wulffPolyDiagY Z) := by
    have e1 : wulffPolyEdgesY Z = wulffPolyEdgesX (wulffPolyDiagY Z) := by
      simp [wulffPolyEdgesY, wulffPolyEdgesX, wulffPolyDiagY, List.map_map, Function.comp_def]
    have e2 : wulffPolyXSum (wulffPolyDiagY Z) = wulffPolyYSum Z := by
      simp [wulffPolyXSum, wulffPolyYSum, wulffPolyDiagY, List.map_map, Function.comp_def]
    have e3 : wulffPolyDiagX (wulffPolyDiagY Z) = wulffPolyDiagY Z := by
      simp [wulffPolyDiagX, wulffPolyDiagY, List.map_map, Function.comp_def]
    have h := wulffPolyShoelace_eq_mixed w' (wulffPolyDiagY Z) (by rw [e2, hYZ])
    rw [e3] at h
    rw [e1]
    exact h
  -- energy
  have hE : wulffPolyMixed Z = wulffWalkSetEnergy K L := by
    have e1 : wulffWalkSetEnergy K L = wulffWalkSetEnergy PH L := by
      unfold wulffWalkSetEnergy
      congr 1
      apply List.map_congr_left
      intro e he
      obtain ⟨t, ht, hdt⟩ := hdir e he
      rw [wcf_support_congr K e.1 t.1 hdt, wcf_support_congr PH e.1 t.1 hdt, hsupp t ht]
    have e2 : PH = wulffPolyHalfPlanes w' Z := (wulff_halfplanes_eq_convexHull w' Z hAZ hzZ hYZ).symm
    have e3 : wulffWalkEnergy w' Z L = wulffPolyEnergy w' Z := by
      unfold wulffWalkEnergy wulffPolyEnergy
      rw [show (Z.map fun t => wulffWalkLength L t.1) = Z.map (fun t => t.2.1) by
        simp [hZdef, List.map_map, Function.comp_def]]
    rw [e1, e2, wulff_walk_set_energy_eq w' Z hAZ hzZ hYZ L,
      wulff_walk_cryst_energy_facet w' Z hAZ hzZ hYZ L hdirZ, e3,
      wulffPolyEnergy_eq_mixed w' Z hXZ hYZ]
  refine ⟨w', Z, hZx, hzZ, hYZ, hposZ, hPH, hKsub, hsupp, hvol, hQz, hE⟩

/-- **Minkowski stability for the circumscribed facet polygon.** For admissible angles and lengths
`x` (the facet list `T`) there is `c > 0`, depending only on `T`, such that every closed facet walk
with lengths `x` (hypotheses of `wulff_walk_area_le`) and `S(L) > 0` has a circumscribed facet polygon
`(φᵢ, xᵢ, zᵢ)` as in `wulff_walk_circumscribed_facet_polygon` with
`c ∑ᵢ (Q(x) zᵢ − B(x,z) xᵢ)² ≤ Q(x) ((S + |T|(Q(x) − S)/2)² − Q(z) Q(x))`. -/
theorem wulff_walk_circumscribed_stability (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (v : ℝ × ℝ) (L : List (ℝ × ℝ)), (∀ e ∈ L, 0 ≤ e.2) →
      (∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1) →
      (∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) → wulffWalkSum L = 0 →
      0 < wulffPolyShoelace v (wulffWalkEdges L) →
      ∃ (w : ℝ × ℝ) (Z : List (ℝ × ℝ × ℝ)),
        Z.map (fun t => (t.1, t.2.1)) = T.map (fun t => (t.1, t.2.1)) ∧
        (∀ t ∈ Z, 0 ≤ t.2.2) ∧ wulffPolyYSum Z = 0 ∧
        convexHull ℝ {u | u ∈ wulffWalkVerts v L} ⊆ convexHull ℝ {u | u ∈ wulffPolyVerts w Z} ∧
        2 * (MeasureTheory.volume (convexHull ℝ {u | u ∈ wulffWalkVerts v L})).toReal ≤
          wulffPolyShoelace w (wulffPolyEdgesY Z) ∧
        wulffPolyMixed Z = wulffWalkSetEnergy (convexHull ℝ {u | u ∈ wulffWalkVerts v L}) L ∧
        c * (Z.map fun t => (wulffPolyMixed (wulffPolyDiagX T) * t.2.2 -
            wulffPolyMixed Z * t.2.1) ^ 2).sum ≤
          wulffPolyMixed (wulffPolyDiagX T) *
            ((wulffPolyShoelace v (wulffWalkEdges L) + T.length *
                (wulffPolyMixed (wulffPolyDiagX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2) ^ 2 -
              wulffPolyShoelace w (wulffPolyEdgesY Z) * wulffPolyMixed (wulffPolyDiagX T)) := by
  by_cases hT : wulffPolyXSum T = 0 ∧ 0 < wulffPolyMixed (wulffPolyDiagX T)
  swap
  · refine ⟨1, one_pos, ?_⟩
    intro v L hL hdir hlen hclosed hpos
    exfalso
    apply hT
    obtain ⟨hX, hle⟩ := wulff_walk_area_le v v T L hA hL hdir hlen hclosed
    refine ⟨hX, ?_⟩
    rw [wulffPolyShoelace_eq_mixed v T hX] at hle
    linarith
  obtain ⟨hX, hQ⟩ := hT
  obtain ⟨T₀, hT₀⟩ : ∃ T₀, T₀ = wulffPolyDiagX T := ⟨_, rfl⟩
  have hA0 : WulffPolyAngles (T₀.map Prod.fst) := by
    have : T₀.map Prod.fst = T.map Prod.fst := by
      simp [hT₀, wulffPolyDiagX, List.map_map, Function.comp_def]
    rw [this]; exact hA
  have hY0 : wulffPolyYSum T₀ = 0 := by
    have : wulffPolyYSum T₀ = wulffPolyXSum T := by
      simp [hT₀, wulffPolyXSum, wulffPolyYSum, wulffPolyDiagX, List.map_map, Function.comp_def]
    rw [this, hX]
  have hD0 : wulffPolyDiagY T₀ = T₀ := by
    simp [hT₀, wulffPolyDiagY, wulffPolyDiagX, List.map_map, Function.comp_def]
  have hW0 : 0 < wulffPolyMixed (wulffPolyDiagY T₀) := by rw [hD0, hT₀]; exact hQ
  obtain ⟨c, hc, hstab⟩ := wulff_polygon_minkowski_stability T₀ hA0 hY0 hW0
  refine ⟨c, hc, ?_⟩
  intro v L hL hdir hlen hclosed hpos
  obtain ⟨w, Z, hZx, hzZ, hYZ, -, -, hKsub, -, hvol, hQz, hE⟩ :=
    wulff_walk_circumscribed_facet_polygon v T L hA hL hdir hlen hclosed hpos.ne'
  refine ⟨w, Z, hZx, hzZ, hYZ, hKsub, hvol, hE, ?_⟩
  -- the list `(φᵢ, zᵢ, xᵢ)`
  obtain ⟨T', hT'def⟩ : ∃ T', T' = wulffPolySwap Z := ⟨_, rfl⟩
  have hT'map : T'.map (fun t => (t.1, t.2.2)) = T₀.map (fun t => (t.1, t.2.2)) := by
    have e1 : T'.map (fun t => (t.1, t.2.2)) = Z.map (fun t => (t.1, t.2.1)) := by
      simp [hT'def, wulffPolySwap, List.map_map, Function.comp_def]
    have e2 : T₀.map (fun t => (t.1, t.2.2)) = T.map (fun t => (t.1, t.2.1)) := by
      simp [hT₀, wulffPolyDiagX, List.map_map, Function.comp_def]
    rw [e1, e2, hZx]
  have hXT' : wulffPolyXSum T' = 0 := by
    have : wulffPolyXSum T' = wulffPolyYSum Z := by
      simp [hT'def, wulffPolySwap, wulffPolyXSum, wulffPolyYSum, List.map_map, Function.comp_def]
    rw [this, hYZ]
  have h42 := hstab T' hT'map hXT'
  have hXZ : wulffPolyXSum Z = 0 := by rw [wcf_xsum_congr Z T hZx]; exact hX
  have hsym : wulffPolyMixed T' = wulffPolyMixed Z := by
    have := wcf_mixed_swap Z
    rw [hXZ, hYZ] at this
    simp only [wulffPolyCross, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero] at this
    rw [hT'def]
    linarith
  have hdiag : wulffPolyDiagX T' = wulffPolyDiagY Z := by
    simp [hT'def, wulffPolySwap, wulffPolyDiagX, wulffPolyDiagY, List.map_map, Function.comp_def]
  rw [hD0, hT₀, hsym, hdiag, ← hQz] at h42
  have hlist : (T'.map fun t => (wulffPolyMixed (wulffPolyDiagX T) * t.2.1 -
        wulffPolyMixed Z * t.2.2) ^ 2) =
      (Z.map fun t => (wulffPolyMixed (wulffPolyDiagX T) * t.2.2 - wulffPolyMixed Z * t.2.1) ^ 2) := by
    rw [hT'def]
    simp [wulffPolySwap, List.map_map, Function.comp_def]
  rw [hlist] at h42
  -- `S ≤ B ≤ S + |T| δ / 2` (`wulff_walk_hull_energy_gap_facets`)
  have h52 := wulff_walk_hull_energy_gap_facets v v T L hA hL hdir hlen hclosed
  rw [wulffPolyShoelace_eq_mixed v T hX, ← hE] at h52
  obtain ⟨hlo, hhi⟩ := h52
  have hB0 : 0 ≤ wulffPolyMixed Z := by linarith
  have hsq : wulffPolyMixed Z ^ 2 ≤ (wulffPolyShoelace v (wulffWalkEdges L) + T.length *
      (wulffPolyMixed (wulffPolyDiagX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2) ^ 2 := by
    nlinarith
  have := mul_le_mul_of_nonneg_left hsq hQ.le
  nlinarith [h42, this]

/-! ### Hausdorff form against the convex rearrangement -/

private theorem wcf_verts_congr : ∀ (U T : List (ℝ × ℝ × ℝ)) (b : ℝ × ℝ),
    U.map (fun t => (t.1, t.2.2)) = T.map (fun t => (t.1, t.2.2)) →
      wulffPolyVerts b U = wulffPolyVerts b T
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | u :: U, t :: T, b, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [wulffPolyVerts]
    rw [h1, h2, wcf_verts_congr U T _ h3]

private theorem wcf_cs {α : Type*} (f : α → ℝ) : ∀ U : List α,
    (U.map fun t => |f t|).sum ^ 2 ≤ U.length * (U.map fun t => f t ^ 2).sum
  | [] => by simp
  | t :: U => by
    have ih := wcf_cs f U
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

/-- **The circumscribed facet polygon is Hausdorff-close to a dilate of the convex rearrangement.**
For admissible angles and lengths `x` there is `C > 0`, depending only on `T`, such that every closed
facet walk with lengths `x` and `S(L) > 0` has a circumscribed facet polygon `P_H` (lengths `zᵢ`, as in
`wulff_walk_circumscribed_facet_polygon`) for which, with `λ = B(x,z)/Q(x)` and `η = ∑ᵢ |zᵢ − λ xᵢ|`:
`C η² ≤ (S + |T|(Q(x) − S)/2)² − Q(z) Q(x)`, and `P_H` and `c + λ R(L)` are within Hausdorff
distance `η` (sup norm), where `R(L)` is the convex rearrangement started at any `v'` and
`c = w − λ v'`. -/
theorem wulff_walk_circumscribed_near_rearrangement (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v v' : ℝ × ℝ) (L : List (ℝ × ℝ)), (∀ e ∈ L, 0 ≤ e.2) →
      (∀ e ∈ L, ∃ t ∈ T, wulffPolyDir e.1 = wulffPolyDir t.1) →
      (∀ t ∈ T, wulffWalkLength L t.1 = t.2.1) → wulffWalkSum L = 0 →
      0 < wulffPolyShoelace v (wulffWalkEdges L) →
      ∃ (w : ℝ × ℝ) (Z : List (ℝ × ℝ × ℝ)),
        Z.map (fun t => (t.1, t.2.1)) = T.map (fun t => (t.1, t.2.1)) ∧
        (∀ t ∈ Z, 0 ≤ t.2.2) ∧ wulffPolyYSum Z = 0 ∧
        convexHull ℝ {u | u ∈ wulffWalkVerts v L} ⊆ convexHull ℝ {u | u ∈ wulffPolyVerts w Z} ∧
        2 * (MeasureTheory.volume (convexHull ℝ {u | u ∈ wulffWalkVerts v L})).toReal ≤
          wulffPolyShoelace w (wulffPolyEdgesY Z) ∧
        wulffPolyMixed Z = wulffWalkSetEnergy (convexHull ℝ {u | u ∈ wulffWalkVerts v L}) L ∧
        ∀ lam η : ℝ, lam = wulffPolyMixed Z / wulffPolyMixed (wulffPolyDiagX T) →
          η = (Z.map fun t => |t.2.2 - lam * t.2.1|).sum →
          C * η ^ 2 ≤
            (wulffPolyShoelace v (wulffWalkEdges L) + T.length *
                (wulffPolyMixed (wulffPolyDiagX T) - wulffPolyShoelace v (wulffWalkEdges L)) / 2) ^ 2 -
              wulffPolyShoelace w (wulffPolyEdgesY Z) * wulffPolyMixed (wulffPolyDiagX T) ∧
          (∀ p ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w Z},
            ∃ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts v' (wulffPolyDiagX T)},
              ‖p - ((w - lam • v') + lam • q)‖ ≤ η) ∧
          (∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts v' (wulffPolyDiagX T)},
            ∃ p ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w Z},
              ‖p - ((w - lam • v') + lam • q)‖ ≤ η) := by
  by_cases hQ : 0 < wulffPolyMixed (wulffPolyDiagX T)
  swap
  · refine ⟨1, one_pos, ?_⟩
    intro v v' L hL hdir hlen hclosed hpos
    exfalso
    apply hQ
    obtain ⟨hX, hle⟩ := wulff_walk_area_le v v T L hA hL hdir hlen hclosed
    rw [wulffPolyShoelace_eq_mixed v T hX] at hle
    linarith
  obtain ⟨c, hc, h55⟩ := wulff_walk_circumscribed_stability T hA
  set Qx := wulffPolyMixed (wulffPolyDiagX T) with hQxdef
  have hn1 : (0 : ℝ) < T.length + 1 := by positivity
  have hQ0 : Qx ≠ 0 := hQ.ne'
  refine ⟨c * Qx / (T.length + 1), div_pos (mul_pos hc hQ) hn1, ?_⟩
  intro v v' L hL hdir hlen hclosed hpos
  obtain ⟨w, Z, hZx, hzZ, hYZ, hKsub, hvol, hE, hineq⟩ :=
    h55 v L hL hdir hlen hclosed hpos
  refine ⟨w, Z, hZx, hzZ, hYZ, hKsub, hvol, hE, ?_⟩
  intro lam η hlam hη
  have hlen' : Z.length = T.length := by
    have := congrArg List.length hZx
    simpa using this
  -- the Hausdorff estimate, from `wulff_poly_hull_lipschitz` with `U = (φᵢ, zᵢ, xᵢ)`
  have hU1 : (wulffPolyDiagX (wulffPolySwap Z)).map (fun t => (t.1, t.2.2)) =
      Z.map (fun t => (t.1, t.2.2)) := by
    simp [wulffPolyDiagX, wulffPolySwap, List.map_map, Function.comp_def]
  have hU2 : (wulffPolySwap Z).map (fun t => (t.1, t.2.2)) =
      (wulffPolyDiagX T).map (fun t => (t.1, t.2.2)) := by
    have e1 : (wulffPolySwap Z).map (fun t => (t.1, t.2.2)) = Z.map (fun t => (t.1, t.2.1)) := by
      simp [wulffPolySwap, List.map_map, Function.comp_def]
    have e2 : (wulffPolyDiagX T).map (fun t => (t.1, t.2.2)) = T.map (fun t => (t.1, t.2.1)) := by
      simp [wulffPolyDiagX, List.map_map, Function.comp_def]
    rw [e1, e2, hZx]
  have hηU : ((wulffPolySwap Z).map fun t => |t.2.1 - lam * t.2.2|).sum = η := by
    rw [hη]
    simp [wulffPolySwap, List.map_map, Function.comp_def]
  have hLip := wulff_poly_hull_lipschitz lam (wulffPolySwap Z) (lam • v') v'
  rw [sub_self, norm_zero, zero_add, hηU, wcf_verts_congr _ _ (lam • v') hU1,
    wcf_verts_congr _ _ v' hU2] at hLip
  have htr : ∀ p : ℝ × ℝ, p ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w Z} ↔
      p - (w - lam • v') ∈ convexHull ℝ {u | u ∈ wulffPolyVerts (lam • v') Z} := by
    intro p
    rw [wrb_hull_poly_vadd w, wrb_hull_poly_vadd (lam • v'), Set.mem_vadd_set_iff_neg_vadd_mem,
      Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, vadd_eq_add,
      show -(lam • v') + (p - (w - lam • v')) = -w + p by abel]
  have hnorm : ∀ p q : ℝ × ℝ,
      p - ((w - lam • v') + lam • q) = (p - (w - lam • v')) - lam • q := fun p q => by abel
  refine ⟨?_, ?_, ?_⟩
  · -- the length estimate
    set R := (wulffPolyShoelace v (wulffWalkEdges L) + T.length *
        (Qx - wulffPolyShoelace v (wulffWalkEdges L)) / 2) ^ 2 -
      wulffPolyShoelace w (wulffPolyEdgesY Z) * Qx with hRdef
    set Sq2 := (Z.map fun t => (t.2.2 - lam * t.2.1) ^ 2).sum with hSq2
    have hsq : (Z.map fun t => (Qx * t.2.2 - wulffPolyMixed Z * t.2.1) ^ 2).sum = Qx ^ 2 * Sq2 := by
      rw [hSq2, ← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro t _
      rw [hlam]
      field_simp
    rw [hsq] at hineq
    have h1 : c * Qx * Sq2 ≤ R := by
      have : Qx * (c * Qx * Sq2) ≤ Qx * R := by nlinarith [hineq]
      exact le_of_mul_le_mul_left this hQ
    have hcs := wcf_cs (fun t : ℝ × ℝ × ℝ => t.2.2 - lam * t.2.1) Z
    beta_reduce at hcs
    rw [hlen', ← hη, ← hSq2] at hcs
    have hSq0 : 0 ≤ Sq2 := List.sum_nonneg fun x hx => by
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
      exact sq_nonneg _
    have hcQ : 0 ≤ c * Qx := (mul_pos hc hQ).le
    have h2 : η ^ 2 ≤ (T.length + 1) * Sq2 := by nlinarith
    calc c * Qx / (T.length + 1) * η ^ 2 ≤ c * Qx / (T.length + 1) * ((T.length + 1) * Sq2) :=
          mul_le_mul_of_nonneg_left h2 (div_pos (mul_pos hc hQ) hn1).le
      _ = c * Qx * Sq2 := by
          have hn1' : (T.length : ℝ) + 1 ≠ 0 := hn1.ne'
          field_simp
      _ ≤ R := h1
  · intro p hp
    obtain ⟨q, hq, hpq⟩ := hLip.1 _ ((htr p).1 hp)
    exact ⟨q, hq, by rw [hnorm]; exact hpq⟩
  · intro q hq
    obtain ⟨p', hp', hpq⟩ := hLip.2 q hq
    refine ⟨p' + (w - lam • v'), (htr _).2 (by rwa [add_sub_cancel_right]), ?_⟩
    rw [hnorm, add_sub_cancel_right]
    exact hpq

end Coelestis.Surface
