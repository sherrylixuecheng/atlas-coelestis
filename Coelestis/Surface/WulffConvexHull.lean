import Coelestis.Surface.WulffGeneralWalk
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# SF-09 · The Wulff polygon is the half-plane intersection; set-supremum support function

**Theory.** Planar crystalline Wulff construction, as in `Surface.WulffGeneralWalk`: admissible facet
directions `dᵢ = (cos φᵢ, sin φᵢ)` and a convex closed Wulff polygon with first vertex `w`, edge
lengths `yᵢ ≥ 0`, vertices `vᵢ = w + ∑_{k<i} yₖdₖ` and support numbers `γᵢ = vᵢ × dᵢ = ⟨vᵢ, nᵢ⟩`.
The Wulff set is the half-plane intersection `W = {p : ⟨p, nᵢ⟩ ≤ γᵢ for every facet i}`
(`wulffPolyHalfPlanes`).

**Results.**
* `wulff_halfplanes_eq_convexHull`: `W` is the convex hull of the vertices of the polygon.
* `wulff_support_fn_isGreatest`, `wulff_support_fn_eq_sSup`: the vertex-list support function
  `wulffSupportFn` of `Surface.WulffGeneralWalk` is the greatest value of `⟨p, n(ψ)⟩` on `W`, so it
  equals the set supremum `h_W(n) = sup_{p ∈ W} ⟨p, n⟩` (`wulffSetSupport`) at every direction.
* `wulff_halfplane_walk_energy_sq`, `wulff_halfplane_walk_minimizes`: the Wulff inequality and
  equal-area minimality for closed polygonal walks with arbitrary edge directions, with the
  crystalline energy written in the standard form `∑ ℓₖ h_W(n(ψₖ))`, `h_W` the set supremum over `W`
  (restatements of `wulff_general_walk_energy_sq` and `wulff_general_walk_minimizes`).
* `wulff_tension_convexHull`: for prescribed tensions `γᵢ > 0` on admissible normals, the Wulff
  set `{p : ⟨p, nᵢ⟩ ≤ γᵢ}` is the convex hull of the vertices of the polygon of
  `wulff_tension_shape`, and the vertex-list support function of that polygon is the support
  function of the Wulff set.

**Assumptions.** Admissible facet angles; `W` closed with `yᵢ ≥ 0`; for the energy results as in
`Surface.WulffGeneralWalk`.

**Not covered.** Curved convex bodies and continuous surface tensions, dimension three.

**Proof sketch.** Vertices lie in `W` since `γᵢ = h_W(φᵢ)` (`wulff_support_fn_facet`) and the
vertex-list maximum bounds every vertex; `W` is convex, so the hull is inside `W`. Conversely, for
`p ∈ W` and any `ψ`, the facet reduction of the one-edge walk `[(ψ, 1)]` writes `d(ψ)` as a
nonnegative combination `∑ ℓₖ d(φ_{i_k})` of facet directions with `h_W(ψ) = ∑ ℓₖ γ_{i_k}`; hence
`⟨p, n(ψ)⟩ ≤ h_W(ψ)`. If `p` were outside the (closed, convex) hull, a separating linear functional
`f`, written as `f(q) = r ⟨q, n(ψ)⟩` with `r > 0`, would give `f(p) > f(v)` for the vertex `v`
attaining `h_W(ψ)`, contradicting the bound.

Catalogue: SF-09 (unnumbered helpers).
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

/-- The half-plane intersection `{p : ⟨p, nᵢ⟩ ≤ γᵢ}` with the support numbers
`γᵢ = (w + ∑_{k<i} yₖdₖ) × dᵢ` of the polygon with first vertex `w` and edge list `T`. -/
noncomputable def wulffPolyHalfPlanes (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p | ∀ (P Q : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ), T = P ++ t :: Q →
    wulffPolyCross p (wulffPolyDir t.1) ≤ wulffPolyCross (w + wulffPolyYSum P) (wulffPolyDir t.1)}

/-- Support function of a set `S` at the outward normal `n(ψ) = (sin ψ, −cos ψ)`:
`sup_{p ∈ S} ⟨p, n(ψ)⟩`, with `⟨p, n(ψ)⟩ = p × (cos ψ, sin ψ)`. -/
noncomputable def wulffSetSupport (S : Set (ℝ × ℝ)) (ψ : ℝ) : ℝ :=
  sSup ((fun p => wulffPolyCross p (wulffPolyDir ψ)) '' S)

/-- Anisotropic energy `∑ₖ ℓₖ h_S(n(ψₖ))` of a polygonal walk, `h_S` the support function of `S`. -/
noncomputable def wulffWalkSetEnergy (S : Set (ℝ × ℝ)) (L : List (ℝ × ℝ)) : ℝ :=
  (L.map fun e => e.2 * wulffSetSupport S e.1).sum

/-! ### Small helpers -/

private theorem ch_cross_add (p a b : ℝ × ℝ) :
    wulffPolyCross p (a + b) = wulffPolyCross p a + wulffPolyCross p b := by
  simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add]; ring

private theorem ch_cross_smul (p d : ℝ × ℝ) (c : ℝ) :
    wulffPolyCross p (c • d) = c * wulffPolyCross p d := by
  simp only [wulffPolyCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

private theorem ch_cross_comb (x y d : ℝ × ℝ) (a b : ℝ) :
    wulffPolyCross (a • x + b • y) d = a * wulffPolyCross x d + b * wulffPolyCross y d := by
  simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]; ring

private theorem ch_le_foldr (a : ℝ) : ∀ l : List ℝ, ∀ x ∈ l, x ≤ l.foldr max a
  | [], x, hx => absurd hx (by simp)
  | y :: l, x, hx => by
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (ch_le_foldr a l x hx) (le_max_right _ _)

private theorem ch_foldr_mem (a : ℝ) : ∀ l : List ℝ, l.foldr max a = a ∨ l.foldr max a ∈ l
  | [] => Or.inl rfl
  | x :: l => by
    rw [List.foldr_cons]
    rcases max_choice x (l.foldr max a) with h' | h'
    · exact Or.inr (by rw [h']; simp)
    · rcases ch_foldr_mem a l with h | h
      · exact Or.inl (by rw [h', h])
      · exact Or.inr (by rw [h']; exact List.mem_cons_of_mem _ h)

private theorem ch_head_mem (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) : w ∈ wulffPolyVerts w T := by
  cases T <;> simp [wulffPolyVerts]

/-- The vertex-list maximum is attained at a vertex. -/
private theorem ch_attained (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (ψ : ℝ) :
    ∃ v ∈ wulffPolyVerts w T, wulffSupportFn w T ψ = wulffPolyCross v (wulffPolyDir ψ) := by
  unfold wulffSupportFn
  rcases ch_foldr_mem (wulffPolyCross w (wulffPolyDir ψ))
      ((wulffPolyVerts w T).map fun p => wulffPolyCross p (wulffPolyDir ψ)) with h | h
  · exact ⟨w, ch_head_mem w T, h⟩
  · obtain ⟨v, hv, hv'⟩ := List.mem_map.mp h
    exact ⟨v, hv, hv'.symm⟩

private theorem ch_vert_le (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (ψ : ℝ) (u : ℝ × ℝ)
    (hu : u ∈ wulffPolyVerts w T) :
    wulffPolyCross u (wulffPolyDir ψ) ≤ wulffSupportFn w T ψ :=
  ch_le_foldr _ _ _ (List.mem_map_of_mem hu)

private theorem ch_mem_iff (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2) (hY : wulffPolyYSum T = 0)
    (p : ℝ × ℝ) :
    p ∈ wulffPolyHalfPlanes w T ↔
      ∀ t ∈ T, wulffPolyCross p (wulffPolyDir t.1) ≤ wulffSupportFn w T t.1 := by
  constructor
  · intro hp t ht
    obtain ⟨P, Q, hT⟩ := List.append_of_mem ht
    rw [wulff_support_fn_facet w T hA hy hY P Q t hT]
    exact hp P Q t hT
  · intro hp P Q t hT
    rw [← wulff_support_fn_facet w T hA hy hY P Q t hT]
    exact hp t (by rw [hT]; simp)

private theorem ch_walk_bound (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (p : ℝ × ℝ) :
    ∀ L : List (ℝ × ℝ), (∀ e ∈ L, 0 ≤ e.2) →
      (∀ e ∈ L, wulffPolyCross p (wulffPolyDir e.1) ≤ wulffSupportFn w T e.1) →
      wulffPolyCross p (wulffWalkSum L) ≤ wulffWalkCrystEnergy w T L
  | [], _, _ => by simp [wulffWalkSum, wulffWalkEdges, wulffWalkCrystEnergy, wulffPolyCross]
  | e :: L, hL, hb => by
    have hs : wulffWalkSum (e :: L) = e.2 • wulffPolyDir e.1 + wulffWalkSum L := by
      simp [wulffWalkSum, wulffWalkEdges, wulffWalkVec]
    have hc : wulffWalkCrystEnergy w T (e :: L) =
        e.2 * wulffSupportFn w T e.1 + wulffWalkCrystEnergy w T L := by
      simp [wulffWalkCrystEnergy]
    rw [hs, hc, ch_cross_add, ch_cross_smul]
    have ih := ch_walk_bound w T p L (fun f hf => hL f (List.mem_cons_of_mem _ hf))
      (fun f hf => hb f (List.mem_cons_of_mem _ hf))
    have h1 := mul_le_mul_of_nonneg_left (hb e (by simp)) (hL e (by simp))
    linarith

/-- Every point of the half-plane intersection satisfies `⟨p, n(ψ)⟩ ≤ h_W(ψ)` in every direction. -/
private theorem ch_support_bound (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2) (hY : wulffPolyYSum T = 0)
    (p : ℝ × ℝ) (hp : p ∈ wulffPolyHalfPlanes w T) (ψ : ℝ) :
    wulffPolyCross p (wulffPolyDir ψ) ≤ wulffSupportFn w T ψ := by
  have hmem := (ch_mem_iff w T hA hy hY p).mp hp
  obtain ⟨L', hdir, hnn, hsum, -, hen⟩ :=
    wulff_walk_facet_reduction w T hA hy hY [(ψ, 1)] 0 (by simp)
  have hfac := wulff_walk_cryst_energy_facet w T hA hy hY L' (fun e he => by
    obtain ⟨t, ht, het⟩ := hdir e he
    exact ⟨t, ht, by rw [het]⟩)
  have hb := ch_walk_bound w T p L' hnn (fun e he => by
    obtain ⟨t, ht, het⟩ := hdir e he
    rw [het]; exact hmem t ht)
  have h1 : wulffWalkSum [(ψ, (1 : ℝ))] = wulffPolyDir ψ := by
    simp [wulffWalkSum, wulffWalkEdges, wulffWalkVec]
  have h2 : wulffWalkCrystEnergy w T [(ψ, (1 : ℝ))] = wulffSupportFn w T ψ := by
    simp [wulffWalkCrystEnergy]
  rw [hsum, h1, hfac, hen, h2] at hb
  exact hb

private theorem ch_convex (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) :
    Convex ℝ (wulffPolyHalfPlanes w T) := by
  intro x hx y hy a b ha hb hab
  simp only [wulffPolyHalfPlanes, Set.mem_ofPred_eq] at hx hy ⊢
  intro P Q t hT
  rw [ch_cross_comb]
  have h1 := mul_le_mul_of_nonneg_left (hx P Q t hT) ha
  have h2 := mul_le_mul_of_nonneg_left (hy P Q t hT) hb
  have h3 : a * wulffPolyCross (w + wulffPolyYSum P) (wulffPolyDir t.1) +
      b * wulffPolyCross (w + wulffPolyYSum P) (wulffPolyDir t.1) =
      wulffPolyCross (w + wulffPolyYSum P) (wulffPolyDir t.1) := by
    rw [← add_mul, hab, one_mul]
  linarith

private theorem ch_verts_sub (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2) (hY : wulffPolyYSum T = 0) :
    {u | u ∈ wulffPolyVerts w T} ⊆ wulffPolyHalfPlanes w T := fun u hu =>
  (ch_mem_iff w T hA hy hY u).mpr (fun t _ => ch_vert_le w T t.1 u hu)

private theorem ch_dual (f : StrongDual ℝ (ℝ × ℝ)) (q : ℝ × ℝ) :
    f q = q.1 * f (1, 0) + q.2 * f (0, 1) := by
  have hq : q = q.1 • ((1 : ℝ), (0 : ℝ)) + q.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hq]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private theorem ch_polar (a b : ℝ) (h : ¬ (a = 0 ∧ b = 0)) :
    ∃ (r ψ : ℝ), 0 < r ∧ ∀ q : ℝ × ℝ,
      q.1 * a + q.2 * b = r * wulffPolyCross q (wulffPolyDir ψ) := by
  have hz : (⟨-b, a⟩ : ℂ) ≠ 0 := by
    intro hz
    apply h
    have h1 := congrArg Complex.re hz
    have h2 := congrArg Complex.im hz
    simp only [Complex.zero_re, Complex.zero_im] at h1 h2
    exact ⟨h2, by linarith⟩
  have hr : 0 < ‖(⟨-b, a⟩ : ℂ)‖ := norm_pos_iff.mpr hz
  refine ⟨‖(⟨-b, a⟩ : ℂ)‖, Complex.arg ⟨-b, a⟩, hr, fun q => ?_⟩
  have hc := Complex.cos_arg hz
  have hs := Complex.sin_arg (⟨-b, a⟩ : ℂ)
  simp only [wulffPolyCross, wulffPolyDir, hc, hs]
  field_simp
  ring

/-! ### Main theorems -/

/-- **The Wulff polygon is the half-plane intersection.** For the convex closed Wulff polygon, the
set `{p : ⟨p, nᵢ⟩ ≤ γᵢ}` cut out by its support numbers is the convex hull of its vertices. -/
theorem wulff_halfplanes_eq_convexHull (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) :
    wulffPolyHalfPlanes w T = convexHull ℝ {u | u ∈ wulffPolyVerts w T} := by
  apply Set.Subset.antisymm
  · intro p hp
    by_contra hpC
    obtain ⟨f, u, hf, hu⟩ := _root_.geometric_hahn_banach_closed_point
      (convex_convexHull ℝ _) ((List.finite_toSet _).isClosed_convexHull ℝ) hpC
    have hw : w ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w T} :=
      subset_convexHull ℝ _ (ch_head_mem w T)
    by_cases h0 : f (1, 0) = 0 ∧ f (0, 1) = 0
    · have h1 := hf w hw
      rw [ch_dual f w, h0.1, h0.2] at h1
      rw [ch_dual f p, h0.1, h0.2] at hu
      linarith
    · obtain ⟨r, ψ, hr, hq⟩ := ch_polar _ _ h0
      obtain ⟨v, hv, hvψ⟩ := ch_attained w T ψ
      have h1 := hf v (subset_convexHull ℝ _ hv)
      rw [ch_dual f v, hq] at h1
      rw [ch_dual f p, hq] at hu
      have h2 := ch_support_bound w T hA hy hY p hp ψ
      rw [hvψ] at h2
      nlinarith [mul_le_mul_of_nonneg_left h2 hr.le]
  · exact convexHull_min (ch_verts_sub w T hA hy hY) (ch_convex w T)

/-- **The vertex-list support function is the support function of `W`.** `h_W(ψ)` is the greatest
value of `⟨p, n(ψ)⟩` over the half-plane intersection `W`, for every direction `ψ`. -/
theorem wulff_support_fn_isGreatest (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (ψ : ℝ) :
    IsGreatest ((fun p => wulffPolyCross p (wulffPolyDir ψ)) '' wulffPolyHalfPlanes w T)
      (wulffSupportFn w T ψ) := by
  obtain ⟨v, hv, hvψ⟩ := ch_attained w T ψ
  refine ⟨⟨v, ch_verts_sub w T hA hy hY hv, hvψ.symm⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact ch_support_bound w T hA hy hY p hp ψ

/-- **Set-supremum form.** `wulffSupportFn w T ψ = sup_{p ∈ W} ⟨p, n(ψ)⟩`. -/
theorem wulff_support_fn_eq_sSup (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (ψ : ℝ) :
    wulffSupportFn w T ψ = wulffSetSupport (wulffPolyHalfPlanes w T) ψ :=
  (wulff_support_fn_isGreatest w T hA hy hY ψ).csSup_eq.symm

/-- The energy with the set-supremum support function of `W` equals the vertex-list energy. -/
theorem wulff_walk_set_energy_eq (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (L : List (ℝ × ℝ)) :
    wulffWalkSetEnergy (wulffPolyHalfPlanes w T) L = wulffWalkCrystEnergy w T L := by
  simp only [wulffWalkSetEnergy, wulffWalkCrystEnergy, ← wulff_support_fn_eq_sSup w T hA hy hY]

/-- **Wulff inequality, standard energy form.** For every closed walk with nonnegative lengths and
arbitrary edge directions, `(2A(L)) (2A(W)) ≤ E(L)²` with `E(L) = ∑ ℓₖ h_W(n(ψₖ))` and
`h_W(n) = sup_{p ∈ W} ⟨p, n⟩`, `W` the half-plane intersection. -/
theorem wulff_halfplane_walk_energy_sq (v v' w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (L : List (ℝ × ℝ)) (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace v' (wulffPolyEdgesY T))
    (hL : ∀ e ∈ L, 0 ≤ e.2) (hclosed : wulffWalkSum L = 0) :
    wulffPolyShoelace v (wulffWalkEdges L) * wulffPolyShoelace v' (wulffPolyEdgesY T) ≤
      wulffWalkSetEnergy (wulffPolyHalfPlanes w T) L ^ 2 := by
  rw [wulff_walk_set_energy_eq w T hA hy hY L]
  exact wulff_general_walk_energy_sq v v' w T L hA hy hY hW hL hclosed

/-- **Wulff minimality, standard energy form.** Among closed walks with the area of `W`, `W` has
least energy `∑ ℓₖ h_W(n(ψₖ))`, `h_W` the set-supremum support function of `W`. -/
theorem wulff_halfplane_walk_minimizes (v v' w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (L : List (ℝ × ℝ)) (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace v' (wulffPolyEdgesY T))
    (hL : ∀ e ∈ L, 0 ≤ e.2) (hclosed : wulffWalkSum L = 0)
    (hArea : wulffPolyShoelace v (wulffWalkEdges L) = wulffPolyShoelace v' (wulffPolyEdgesY T))
    (hγ : ∀ g ∈ wulffPolySupport w T, 0 ≤ g) :
    wulffPolyEnergy w (wulffPolyDiagY T) ≤ wulffWalkSetEnergy (wulffPolyHalfPlanes w T) L := by
  rw [wulff_walk_set_energy_eq w T hA hy hY L]
  exact wulff_general_walk_minimizes v v' w T L hA hy hY hW hL hclosed hArea hγ

private theorem ch_forall₂_iff (R : ℝ → ℝ × ℝ × ℝ → Prop) : ∀ (w : ℝ × ℝ)
    (K : List (ℝ × ℝ × ℝ)),
    List.Forall₂ R (wulffPolySupport w K) K ↔
      ∀ (P Q : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ), K = P ++ t :: Q →
        R (wulffPolyCross (w + wulffPolyYSum P) (wulffPolyDir t.1)) t
  | w, [] => ⟨fun _ P Q t h => absurd h (by simp), fun _ => List.Forall₂.nil⟩
  | w, k :: K => by
    rw [show wulffPolySupport w (k :: K) = wulffPolyCross w (wulffPolyDir k.1) ::
        wulffPolySupport (w + k.2.2 • wulffPolyDir k.1) K from rfl, List.forall₂_cons,
      ch_forall₂_iff R _ K]
    constructor
    · rintro ⟨hk, hK⟩ P Q t hPQ
      rcases P with _ | ⟨p, P⟩
      · simp only [List.nil_append, List.cons.injEq] at hPQ
        obtain ⟨rfl, rfl⟩ := hPQ
        simpa only [ysum_nil, add_zero] using hk
      · simp only [List.cons_append, List.cons.injEq] at hPQ
        obtain ⟨rfl, hK'⟩ := hPQ
        have := hK P Q t hK'
        rwa [ysum_cons, ← add_assoc]
    · intro h
      refine ⟨?_, fun P Q t hPQ => ?_⟩
      · simpa only [ysum_nil, add_zero] using h [] K k rfl
      · have := h (k :: P) Q t (by rw [hPQ]; rfl)
        rwa [ysum_cons, ← add_assoc] at this

/-- **Prescribed tensions: the Wulff set is the polygon.** For admissible normals and tensions
`γᵢ > 0`, the polygon of `wulff_tension_shape` can be chosen so that the Wulff set
`{p : ⟨p, nᵢ⟩ ≤ γᵢ}` is the convex hull of its vertices and, in every direction `ψ`, the vertex-list
support function of the polygon is the greatest value of `⟨p, n(ψ)⟩` on the Wulff set. -/
theorem wulff_tension_convexHull (G : List (ℝ × ℝ)) (hA : WulffPolyAngles (G.map Prod.fst))
    (hγ : ∀ g ∈ G, 0 < g.2) :
    ∃ (w : ℝ × ℝ) (K : List (ℝ × ℝ × ℝ)),
      K.map (fun k => (k.1, k.2.1)) = G ∧ (∀ k ∈ K, 0 ≤ k.2.2) ∧ wulffPolyYSum K = 0 ∧
      0 < wulffPolyShoelace w (wulffPolyEdgesY K) ∧
      wulffTensionSet G = convexHull ℝ {u | u ∈ wulffPolyVerts w K} ∧
      ∀ ψ : ℝ, IsGreatest ((fun p => wulffPolyCross p (wulffPolyDir ψ)) '' wulffTensionSet G)
        (wulffSupportFn w K ψ) := by
  obtain ⟨-, -, -, w, K, hKG, hy, hY, hpos, -, hiff⟩ := wulff_tension_shape G hA hγ
  have hAK : WulffPolyAngles (K.map Prod.fst) := by
    have hm : K.map Prod.fst = G.map Prod.fst := by
      rw [← hKG, List.map_map]; rfl
    rw [hm]; exact hA
  have hset : wulffTensionSet G = wulffPolyHalfPlanes w K := by
    ext p
    simp only [hiff, ch_forall₂_iff, wulffPolyHalfPlanes, Set.mem_ofPred_eq]
  refine ⟨w, K, hKG, hy, hY, hpos, ?_, fun ψ => ?_⟩
  · rw [hset]; exact wulff_halfplanes_eq_convexHull w K hAK hy hY
  · rw [hset]; exact wulff_support_fn_isGreatest w K hAK hy hY ψ

end Coelestis.Surface
