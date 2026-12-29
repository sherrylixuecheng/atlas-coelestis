import Coelestis.Surface.WulffPolygonMinkowski

/-!
# SF-09 · Wulff shape for prescribed facet tensions (planar, crystalline)

**Theory.** Wulff construction for a crystalline surface energy in the plane. Fix admissible facet
angles `φ₀ < ⋯ < φₘ₋₁` (as in `WulffPolyAngles`: consecutive gaps, including the wrap-around gap,
in `(0, π)`), with edge directions `dᵢ = (cos φᵢ, sin φᵢ)` and outward normals
`nᵢ = (sin φᵢ, −cos φᵢ)`, so `⟨p, nᵢ⟩ = p × dᵢ`. Prescribe tensions `γᵢ > 0`. The Wulff set is
`W = {p : ⟨p, nᵢ⟩ ≤ γᵢ for all i}`.

**Results.**
* `wulff_tension_shape`: `W` is convex, bounded and contains `0` in its interior, and there is a
  closed polygon (edge lengths `yᵢ ≥ 0` on the same directions, start vertex `w`, positive area)
  whose support numbers `hᵢ` (as in `wulffPolySupport`) satisfy `0 ≤ hᵢ ≤ γᵢ`, `hᵢ = γᵢ` on every
  facet of positive length, and `W = {p : ⟨p, nᵢ⟩ ≤ hᵢ for all i}`: the inactive constraints are
  redundant.
* `wulff_tension_minimizes`: such a polygon minimizes the crystalline energy `∑ γᵢ xᵢ` among convex
  polygons `xᵢ ≥ 0` with the same normals and the same area.

**Not covered.** That the polygon's region (convex hull of its vertices) equals `W` and that each
`hᵢ` is attained on `W` (this needs the vertex-containment form of polygon convexity); the equality
case; non-convex competitors; curved bodies; dimension three.

**Proof sketch.** Strong induction on the number of facets. With local slack
`sᵢ = γᵢ₋₁ sin(φᵢ₊₁−φᵢ) + γᵢ₊₁ sin(φᵢ−φᵢ₋₁) − γᵢ sin(φᵢ₊₁−φᵢ₋₁)`, if every `sᵢ ≥ 0` the polygon
with vertices `vᵢ = line i ∩ line i+1` has edge lengths `sᵢ / (sin · sin) ≥ 0` and support numbers
`γ`. If some `sᵢ < 0` then `φᵢ₊₁ − φᵢ₋₁ < π`, facet `i` is dropped (the angles stay admissible),
and it is reinserted with length zero: its support number is a nonnegative combination of its
neighbours' and lies strictly below `γᵢ`. Wrap-around facets are moved inside by cyclic
relabelling. Minimality: `∑ γ x ≥ ∑ h x ≥ ∑ h y ≥ ∑ γ y` by SF-09.3.

Catalogue: SF-09 (proposed SF-09.4, SF-09.5).
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

/-- The Wulff set `{p : ⟨p, nᵢ⟩ ≤ γᵢ}` for entries `(φᵢ, γᵢ)`; `⟨p, nᵢ⟩ = p × dᵢ`. -/
noncomputable def wulffTensionSet (G : List (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p | ∀ g ∈ G, wulffPolyCross p (wulffPolyDir g.1) ≤ g.2}

/-- Entries `(φᵢ, γᵢ, yᵢ)` and competitor lengths `xᵢ` give the entries `(φᵢ, xᵢ, yᵢ)`. -/
def wulffTensionPair (K : List (ℝ × ℝ × ℝ)) (X : List ℝ) : List (ℝ × ℝ × ℝ) :=
  List.zipWith (fun k x => (k.1, x, k.2.2)) K X

/-- Crystalline energy `∑ γᵢ xᵢ` with the tensions `γᵢ` stored in `K`. -/
def wulffTensionEnergy (K : List (ℝ × ℝ × ℝ)) (X : List ℝ) : ℝ :=
  (List.zipWith (fun k x => k.2.1 * x) K X).sum

/-! ### Walks along a polygon -/

private theorem ysum_nil' : wulffPolyYSum [] = 0 := by simp [wulffPolyYSum]

private theorem ysum_cons' (t : ℝ × ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) :
    wulffPolyYSum (t :: T) = t.2.2 • wulffPolyDir t.1 + wulffPolyYSum T := by
  simp [wulffPolyYSum]

private theorem ysum_append' (A B : List (ℝ × ℝ × ℝ)) :
    wulffPolyYSum (A ++ B) = wulffPolyYSum A + wulffPolyYSum B := by
  simp [wulffPolyYSum]

private theorem supp_cons' (w : ℝ × ℝ) (t : ℝ × ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) :
    wulffPolySupport w (t :: T) =
      wulffPolyCross w (wulffPolyDir t.1) :: wulffPolySupport (w + t.2.2 • wulffPolyDir t.1) T := rfl

private theorem energy_cons' (w : ℝ × ℝ) (t : ℝ × ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) :
    wulffPolyEnergy w (t :: T) = wulffPolyCross w (wulffPolyDir t.1) * t.2.1 +
      wulffPolyEnergy (w + t.2.2 • wulffPolyDir t.1) T := by
  simp [wulffPolyEnergy, wulffPolySupport]

private theorem dir_two_pi (a : ℝ) : wulffPolyDir (a + 2 * π) = wulffPolyDir a := by
  simp [wulffPolyDir, cos_add_two_pi, sin_add_two_pi]

/-- `Q hᵢ kᵢ` for every entry, `hᵢ` the support number at the start vertex of edge `i`. -/
private def walkAll (Q : ℝ → ℝ × ℝ × ℝ → Prop) : ℝ × ℝ → List (ℝ × ℝ × ℝ) → Prop
  | _, [] => True
  | w, k :: K => Q (wulffPolyCross w (wulffPolyDir k.1)) k ∧
      walkAll Q (w + k.2.2 • wulffPolyDir k.1) K

private theorem walkAll_iff (Q : ℝ → ℝ × ℝ × ℝ → Prop) : ∀ (w : ℝ × ℝ) (K : List (ℝ × ℝ × ℝ)),
    walkAll Q w K ↔ List.Forall₂ Q (wulffPolySupport w K) K
  | _, [] => ⟨fun _ => List.Forall₂.nil, fun _ => trivial⟩
  | w, k :: K => by
    rw [supp_cons', List.forall₂_cons, ← walkAll_iff Q _ K]
    rfl

private theorem walkAll_append (Q : ℝ → ℝ × ℝ × ℝ → Prop) : ∀ (w : ℝ × ℝ) (A B : List (ℝ × ℝ × ℝ)),
    walkAll Q w (A ++ B) ↔ walkAll Q w A ∧ walkAll Q (w + wulffPolyYSum A) B
  | w, [], B => by simp [walkAll, ysum_nil']
  | w, a :: A, B => by
    simp only [List.cons_append, walkAll, walkAll_append Q _ A B, ysum_cons', add_assoc, and_assoc]

private theorem walkAll_imp {Q Q' : ℝ → ℝ × ℝ × ℝ → Prop} : ∀ (w : ℝ × ℝ) (K : List (ℝ × ℝ × ℝ)),
    (∀ h k, k ∈ K → Q h k → Q' h k) → walkAll Q w K → walkAll Q' w K
  | _, [], _, _ => trivial
  | _, k :: K, hQ, hW =>
    ⟨hQ _ _ (by simp) hW.1, walkAll_imp _ K (fun h k' hk => hQ h k' (by simp [hk])) hW.2⟩

private theorem walkAll_and {Q Q' : ℝ → ℝ × ℝ × ℝ → Prop} : ∀ (w : ℝ × ℝ) (K : List (ℝ × ℝ × ℝ)),
    walkAll Q w K → walkAll Q' w K → walkAll (fun h k => Q h k ∧ Q' h k) w K
  | _, [], _, _ => trivial
  | _, _ :: K, h1, h2 => ⟨⟨h1.1, h2.1⟩, walkAll_and _ K h1.2 h2.2⟩

private theorem walkAll_exists {Q : ℝ → ℝ × ℝ × ℝ → Prop} : ∀ (w : ℝ × ℝ) (K : List (ℝ × ℝ × ℝ)),
    walkAll Q w K → ∀ k ∈ K, ∃ h, Q h k
  | _, [], _, k, hk => absurd hk (by simp)
  | _, _ :: K, hW, k, hk => by
    rcases List.mem_cons.mp hk with rfl | hk
    · exact ⟨_, hW.1⟩
    · exact walkAll_exists _ K hW.2 k hk

private theorem walkAll_const {Q : ℝ → ℝ × ℝ × ℝ → Prop} : ∀ (w : ℝ × ℝ) (K : List (ℝ × ℝ × ℝ)),
    (∀ k ∈ K, k.2.2 = 0) → walkAll Q w K → ∀ k ∈ K, Q (wulffPolyCross w (wulffPolyDir k.1)) k
  | _, [], _, _ => by simp
  | w, k :: K, h0, hW => by
    have e : w + k.2.2 • wulffPolyDir k.1 = w := by rw [h0 k (by simp), zero_smul, add_zero]
    have ih := walkAll_const _ K (fun k' hk' => h0 k' (by simp [hk'])) hW.2
    rw [e] at ih
    intro k' hk'
    rcases List.mem_cons.mp hk' with rfl | hk'
    · exact hW.1
    · exact ih k' hk'

/-- Support number conditions, with the Wulff set `S` lying under every support line. -/
private def rel (S : Set (ℝ × ℝ)) (h : ℝ) (k : ℝ × ℝ × ℝ) : Prop :=
  0 ≤ h ∧ h ≤ k.2.1 ∧ (0 < k.2.2 → h = k.2.1) ∧ ∀ p ∈ S, wulffPolyCross p (wulffPolyDir k.1) ≤ h

/-- A solution of the prescribed-tension problem `G`. -/
private def Sol (G : List (ℝ × ℝ)) (w : ℝ × ℝ) (K : List (ℝ × ℝ × ℝ)) : Prop :=
  K.map (fun k => (k.1, k.2.1)) = G ∧ (∀ k ∈ K, 0 ≤ k.2.2) ∧ (∃ k ∈ K, 0 < k.2.2) ∧
    wulffPolyYSum K = 0 ∧ walkAll (rel (wulffTensionSet G)) w K

/-! ### Vertices, slacks and lengths -/

/-- Intersection of the support line of `a = (φ, γ)` with that of `c`. -/
private noncomputable def vtx (a c : ℝ × ℝ) : ℝ × ℝ :=
  ((c.2 * cos a.1 - a.2 * cos c.1) / sin (c.1 - a.1),
    (c.2 * sin a.1 - a.2 * sin c.1) / sin (c.1 - a.1))

private noncomputable def slack (a b c : ℝ × ℝ) : ℝ :=
  a.2 * sin (c.1 - b.1) + c.2 * sin (b.1 - a.1) - b.2 * sin (c.1 - a.1)

private noncomputable def len (a b c : ℝ × ℝ) : ℝ :=
  slack a b c / (sin (b.1 - a.1) * sin (c.1 - b.1))

private theorem vtx_left (a c : ℝ × ℝ) (h : sin (c.1 - a.1) ≠ 0) :
    wulffPolyCross (vtx a c) (wulffPolyDir a.1) = a.2 := by
  have e : sin (c.1 - a.1) = sin c.1 * cos a.1 - cos c.1 * sin a.1 := sin_sub _ _
  simp only [wulffPolyCross, vtx, wulffPolyDir]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_eq_iff h, e]
  ring

private theorem vtx_right (a c : ℝ × ℝ) (h : sin (c.1 - a.1) ≠ 0) :
    wulffPolyCross (vtx a c) (wulffPolyDir c.1) = c.2 := by
  have e : sin (c.1 - a.1) = sin c.1 * cos a.1 - cos c.1 * sin a.1 := sin_sub _ _
  simp only [wulffPolyCross, vtx, wulffPolyDir]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_eq_iff h, e]
  ring

private theorem step_alg {x y A s c B : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : A * y + s * c = B * x) : A / x + s / (x * y) * c = B / y := by
  rw [← mul_div_mul_right A x hy, div_mul_eq_mul_div, ← add_div, h, mul_comm B x,
    mul_div_mul_left B y hx]

/-- Walking along facet `g` from its start vertex reaches its end vertex. -/
private theorem vtx_step (p g h : ℝ × ℝ) (hx : sin (g.1 - p.1) ≠ 0) (hy : sin (h.1 - g.1) ≠ 0) :
    vtx p g + len p g h • wulffPolyDir g.1 = vtx g h := by
  have kc : sin (h.1 - g.1) * cos p.1 + sin (g.1 - p.1) * cos h.1 = cos g.1 * sin (h.1 - p.1) := by
    simp only [sin_sub]; ring
  have ks : sin (h.1 - g.1) * sin p.1 + sin (g.1 - p.1) * sin h.1 = sin g.1 * sin (h.1 - p.1) := by
    simp only [sin_sub]; ring
  refine Prod.ext ?_ ?_
  · simp only [vtx, len, slack, wulffPolyDir, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    exact step_alg hx hy (by linear_combination g.2 * kc)
  · simp only [vtx, len, slack, wulffPolyDir, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    exact step_alg hx hy (by linear_combination g.2 * ks)

private theorem vtx_period (a c : ℝ × ℝ) :
    vtx a (c.1 + 2 * π, c.2) = vtx (a.1 - 2 * π, a.2) c := by
  have e : c.1 + 2 * π - a.1 = c.1 - (a.1 - 2 * π) := by ring
  simp only [vtx, e, cos_add_two_pi, sin_add_two_pi, cos_sub_two_pi, sin_sub_two_pi]

private theorem slack_period (e b c : ℝ × ℝ) :
    slack e (b.1 + 2 * π, b.2) (c.1 + 2 * π, c.2) = slack (e.1 - 2 * π, e.2) b c := by
  simp only [slack]
  rw [show c.1 + 2 * π - (b.1 + 2 * π) = c.1 - b.1 by ring,
    show b.1 + 2 * π - e.1 = b.1 - (e.1 - 2 * π) by ring,
    show c.1 + 2 * π - e.1 = c.1 - (e.1 - 2 * π) by ring]

/-- `sin(c − a) ⟨v, n_b⟩ = sin(c − b) ⟨v, n_a⟩ + sin(b − a) ⟨v, n_c⟩`. -/
private theorem cross_comb (v : ℝ × ℝ) (a b c : ℝ) :
    sin (c - a) * wulffPolyCross v (wulffPolyDir b) =
      sin (c - b) * wulffPolyCross v (wulffPolyDir a) +
        sin (b - a) * wulffPolyCross v (wulffPolyDir c) := by
  simp only [wulffPolyCross, wulffPolyDir, sin_sub]; ring

private theorem cross_along (v : ℝ × ℝ) (t a : ℝ) :
    wulffPolyCross (v + t • wulffPolyDir a) (wulffPolyDir a) = wulffPolyCross v (wulffPolyDir a) := by
  simp only [wulffPolyCross, wulffPolyDir, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]; ring

/-! ### Angle lists -/

private theorem gaps_tail : ∀ (x : ℝ) (L : List ℝ), WulffPolyGaps (x :: L) → WulffPolyGaps L
  | _, [], _ => trivial
  | _, _ :: _, h => h.2

private theorem gaps_suffix : ∀ (pre L : List ℝ), WulffPolyGaps (pre ++ L) → WulffPolyGaps L
  | [], _, h => h
  | x :: pre, L, h => gaps_suffix pre L (gaps_tail x _ h)

private theorem gaps_cons_congr (x : ℝ) : ∀ (L1 L2 : List ℝ), L1.head? = L2.head? →
    (WulffPolyGaps L1 → WulffPolyGaps L2) → WulffPolyGaps (x :: L1) → WulffPolyGaps (x :: L2)
  | [], [], _, _, _ => trivial
  | [], _ :: _, hh, _, _ => by simp at hh
  | _ :: _, [], hh, _, _ => by simp at hh
  | _ :: _, _ :: _, hh, himp, h => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    exact ⟨h.1, himp h.2⟩

private theorem gaps_drop (a b c : ℝ) (post : List ℝ) (hca : c - a < π) :
    ∀ pre : List ℝ, WulffPolyGaps (pre ++ a :: b :: c :: post) →
      WulffPolyGaps (pre ++ a :: c :: post)
  | [], h => ⟨⟨h.1.1.trans h.2.1.1, hca⟩, h.2.2⟩
  | x :: pre, h => gaps_cons_congr x _ _ (by cases pre <;> simp) (gaps_drop a b c post hca pre) h

private theorem gaps_snoc (y : ℝ) : ∀ (x : ℝ) (l : List ℝ), WulffPolyGaps (x :: l) →
    wulffPolyLast x l < y → y - wulffPolyLast x l < π → WulffPolyGaps (x :: (l ++ [y]))
  | _, [], _, h1, h2 => ⟨⟨h1, h2⟩, trivial⟩
  | _, b :: l, h, h1, h2 => ⟨h.1, gaps_snoc y b l h.2 h1 h2⟩

private theorem last_append : ∀ (x : ℝ) (l : List ℝ) (y : ℝ) (l' : List ℝ),
    wulffPolyLast x (l ++ y :: l') = wulffPolyLast y l'
  | _, [], _, _ => rfl
  | _, b :: l, y, l' => last_append b l y l'

private theorem gaps_mem_bounds : ∀ (x : ℝ) (l : List ℝ), WulffPolyGaps (x :: l) →
    ∀ y ∈ x :: l, x ≤ y ∧ y ≤ wulffPolyLast x l
  | x, [], _, y, hy => by simp at hy; subst hy; exact ⟨le_rfl, le_rfl⟩
  | x, b :: l, h, y, hy => by
    have ih := gaps_mem_bounds b l h.2
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨le_rfl, h.1.1.le.trans (ih b (by simp)).2⟩
    · have := ih y hy; exact ⟨h.1.1.le.trans this.1, this.2⟩

private theorem bracket (t : ℝ) : ∀ (x : ℝ) (l : List ℝ), WulffPolyGaps (x :: l) → x ≤ t →
    t < wulffPolyLast x l → ∃ b ∈ x :: l, ∃ c ∈ x :: l, b ≤ t ∧ t < c ∧ c - b < π
  | x, [], _, h1, h2 => absurd h2 (not_lt.mpr h1)
  | x, b :: l, h, h1, h2 => by
    by_cases hb : t < b
    · exact ⟨x, by simp, b, by simp, h1, hb, h.1.2⟩
    · obtain ⟨u, hu, v, hv, h3⟩ := bracket t b l h.2 (not_lt.mp hb) h2
      exact ⟨u, List.mem_cons_of_mem _ hu, v, List.mem_cons_of_mem _ hv, h3⟩

private theorem angles_gaps {l : List ℝ} (h : WulffPolyAngles l) : WulffPolyGaps l := by
  rcases l with _ | ⟨x, l⟩
  · exact (h : False).elim
  · exact h.1

private theorem angles_span {l : List ℝ} (h : WulffPolyAngles l) :
    ∀ x ∈ l, ∀ y ∈ l, y - x < 2 * π := by
  rcases l with _ | ⟨x0, l⟩
  · exact (h : False).elim
  · intro x hx y hy
    have b1 := gaps_mem_bounds x0 l h.1 x hx
    have b2 := gaps_mem_bounds x0 l h.1 y hy
    linarith [h.2.2]

private theorem angles_len {l : List ℝ} (h : WulffPolyAngles l) : 3 ≤ l.length := by
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
  · exact (h : False).elim
  · simp only [WulffPolyAngles, wulffPolyLast] at h; linarith [h.2.1, pi_pos]
  · simp only [WulffPolyAngles, WulffPolyGaps, wulffPolyLast] at h; linarith [h.1.1.2, h.2.1]
  · simp

private theorem angles_drop (pre post : List (ℝ × ℝ)) (a b c : ℝ × ℝ)
    (hA : WulffPolyAngles ((pre ++ a :: b :: c :: post).map Prod.fst)) (hca : c.1 - a.1 < π) :
    WulffPolyAngles ((pre ++ a :: c :: post).map Prod.fst) := by
  rcases pre with _ | ⟨x, pre⟩
  · simp only [List.nil_append, List.map_cons, WulffPolyAngles, wulffPolyLast] at hA ⊢
    exact ⟨gaps_drop a.1 b.1 c.1 _ hca [] hA.1, hA.2.1, hA.2.2⟩
  · simp only [List.cons_append, List.map_cons, List.map_append, WulffPolyAngles, last_append,
      wulffPolyLast] at hA ⊢
    exact ⟨gaps_drop a.1 b.1 c.1 _ hca (x.1 :: pre.map Prod.fst) hA.1, hA.2.1, hA.2.2⟩

private theorem angles_rotate (g0 : ℝ × ℝ) (tail : List (ℝ × ℝ))
    (hA : WulffPolyAngles ((g0 :: tail).map Prod.fst)) :
    WulffPolyAngles ((tail ++ [(g0.1 + 2 * π, g0.2)]).map Prod.fst) := by
  rcases tail with _ | ⟨g1, tail⟩
  · simp only [List.map_cons, List.map_nil, WulffPolyAngles, wulffPolyLast] at hA
    linarith [hA.2.1, pi_pos]
  · simp only [List.map_cons, WulffPolyAngles, WulffPolyGaps, wulffPolyLast] at hA
    obtain ⟨⟨⟨h01, g01⟩, hg⟩, s1, s2⟩ := hA
    simp only [List.cons_append, List.map_cons, List.map_append, List.map_nil, WulffPolyAngles,
      last_append, wulffPolyLast]
    exact ⟨gaps_snoc _ _ _ hg (by linarith) (by linarith), by linarith, by linarith⟩

private theorem last_fst : ∀ (g : ℝ × ℝ) (l : List (ℝ × ℝ)) (e : ℝ × ℝ),
    (g :: l).getLast? = some e → wulffPolyLast g.1 (l.map Prod.fst) = e.1
  | g, [], e, h => by simp at h; subst h; rfl
  | _, b :: l, e, h => by
    rw [List.getLast?_cons_cons] at h
    exact last_fst b l e h

/-! ### All facets active -/

private def goodW (f : ℝ × ℝ) : ℝ × ℝ → List (ℝ × ℝ) → Prop
  | _, [] => True
  | p, [g] => 0 ≤ slack p g f
  | p, g :: h :: r => 0 ≤ slack p g h ∧ goodW f g (h :: r)

/-- Edge lengths of the polygon cut out by consecutive lines; `p` precedes the list, `f` follows. -/
private noncomputable def walk (f : ℝ × ℝ) : ℝ × ℝ → List (ℝ × ℝ) → List (ℝ × ℝ × ℝ)
  | _, [] => []
  | p, [g] => [(g.1, g.2, len p g f)]
  | p, g :: h :: r => (g.1, g.2, len p g h) :: walk f g (h :: r)

private theorem goodW_of (f : ℝ × ℝ) : ∀ (L : List (ℝ × ℝ)) (p : ℝ × ℝ),
    (∀ b c post, L = b :: c :: post → 0 ≤ slack p b c) →
    (∀ pre a b c post, L = pre ++ a :: b :: c :: post → 0 ≤ slack a b c) →
    (∀ pre a b, p :: L = pre ++ [a, b] → 0 ≤ slack a b f) → goodW f p L
  | [], _, _, _, _ => trivial
  | [g], p, _, _, hE => by simp only [goodW]; exact hE [] p g rfl
  | g :: h :: r, p, h0, hI, hE => by
    simp only [goodW]
    refine ⟨h0 g h r rfl, goodW_of f (h :: r) g ?_ ?_ ?_⟩
    · intro b c post hL; exact hI [] g b c post (by simp [hL])
    · intro pre a b c post hL; exact hI (g :: pre) a b c post (by simp [hL])
    · intro pre a b hL; exact hE (p :: pre) a b (by simp [hL])

private theorem walk_spec (f : ℝ × ℝ) : ∀ (L : List (ℝ × ℝ)) (p g e : ℝ × ℝ),
    WulffPolyGaps (p.1 :: g.1 :: (L.map Prod.fst ++ [f.1])) → goodW f p (g :: L) →
    (g :: L).getLast? = some e →
    (walk f p (g :: L)).map (fun k => (k.1, k.2.1)) = g :: L ∧
    (∀ k ∈ walk f p (g :: L), 0 ≤ k.2.2) ∧
    walkAll (fun h k => h = k.2.1) (vtx p g) (walk f p (g :: L)) ∧
    vtx p g + wulffPolyYSum (walk f p (g :: L)) = vtx e f
  | [], p, g, e, hg, hgood, he => by
    simp only [List.getLast?_singleton, Option.some.injEq] at he
    subst he
    simp only [List.map_nil, List.nil_append, WulffPolyGaps] at hg
    have hx : 0 < sin (g.1 - p.1) := sin_pos_of_pos_of_lt_pi (by linarith [hg.1.1]) hg.1.2
    have hy : 0 < sin (f.1 - g.1) := sin_pos_of_pos_of_lt_pi (by linarith [hg.2.1.1]) hg.2.1.2
    simp only [goodW] at hgood
    refine ⟨by simp [walk], ?_, ?_, ?_⟩
    · intro k hk
      simp only [walk, List.mem_singleton] at hk
      subst hk
      exact div_nonneg hgood (mul_pos hx hy).le
    · simp only [walk, walkAll]
      exact ⟨vtx_right p g hx.ne', trivial⟩
    · simp only [walk, ysum_cons', ysum_nil', add_zero]
      exact vtx_step p g f hx.ne' hy.ne'
  | h :: r, p, g, e, hg, hgood, he => by
    rw [List.getLast?_cons_cons] at he
    simp only [List.map_cons, List.cons_append] at hg
    obtain ⟨⟨hpg, gpg⟩, hg'⟩ := hg
    obtain ⟨⟨hgh, ggh⟩, -⟩ := id hg'
    simp only [goodW] at hgood
    have hx : 0 < sin (g.1 - p.1) := sin_pos_of_pos_of_lt_pi (by linarith) gpg
    have hy : 0 < sin (h.1 - g.1) := sin_pos_of_pos_of_lt_pi (by linarith) ggh
    obtain ⟨m1, m2, m3, m4⟩ := walk_spec f r g h e hg' hgood.2 he
    have hw : walk f p (g :: h :: r) = (g.1, g.2, len p g h) :: walk f g (h :: r) := rfl
    rw [hw]
    refine ⟨by simp [m1], ?_, ?_, ?_⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact div_nonneg hgood.1 (mul_pos hx hy).le
      · exact m2 k hk
    · simp only [walkAll]
      refine ⟨vtx_right p g hx.ne', ?_⟩
      rw [vtx_step p g h hx.ne' hy.ne']
      exact m3
    · rw [ysum_cons', ← add_assoc]
      dsimp only
      rw [vtx_step p g h hx.ne' hy.ne']
      exact m4

/-- No point lies strictly inside every half-plane `⟨p, nᵢ⟩ > 0` of an admissible set. -/
private theorem no_common_vertex (G : List (ℝ × ℝ)) (hA : WulffPolyAngles (G.map Prod.fst))
    (hγ : ∀ g ∈ G, 0 < g.2) (w : ℝ × ℝ)
    (hw : ∀ g ∈ G, wulffPolyCross w (wulffPolyDir g.1) = g.2) : False := by
  rcases G with _ | ⟨g0, tail⟩
  · exact (hA : False).elim
  simp only [List.map_cons, WulffPolyAngles] at hA
  obtain ⟨hgaps, s1, s2⟩ := hA
  obtain ⟨b, hb, c, hc, hbt, htc, hcb⟩ :=
    bracket (g0.1 + π) g0.1 _ hgaps (by linarith [pi_pos]) (by linarith)
  have hb' : b ∈ (g0 :: tail).map Prod.fst := hb
  have hc' : c ∈ (g0 :: tail).map Prod.fst := hc
  obtain ⟨gb, hgb, rfl⟩ := List.mem_map.mp hb'
  obtain ⟨gc, hgc, rfl⟩ := List.mem_map.mp hc'
  have key := cross_comb w gb.1 (g0.1 + π) gc.1
  have h0 := hw g0 (by simp)
  have e : wulffPolyCross w (wulffPolyDir (g0.1 + π)) = -g0.2 := by
    rw [← h0]; simp only [wulffPolyCross, wulffPolyDir, sin_add_pi, cos_add_pi]; ring
  rw [e, hw gb hgb, hw gc hgc] at key
  have p1 : 0 < sin (gc.1 - gb.1) := sin_pos_of_pos_of_lt_pi (by linarith) hcb
  have p2 : 0 < sin (gc.1 - (g0.1 + π)) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have p3 : 0 ≤ sin (g0.1 + π - gb.1) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  nlinarith [mul_pos p1 (hγ g0 (by simp)), mul_pos p2 (hγ gb hgb), mul_nonneg p3 (hγ gc hgc).le]

private theorem sol_direct (g0 : ℝ × ℝ) (tail : List (ℝ × ℝ)) (e : ℝ × ℝ)
    (he : (g0 :: tail).getLast? = some e)
    (hA : WulffPolyAngles ((g0 :: tail).map Prod.fst)) (hγ : ∀ g ∈ g0 :: tail, 0 < g.2)
    (hgood : goodW (g0.1 + 2 * π, g0.2) (e.1 - 2 * π, e.2) (g0 :: tail)) :
    ∃ w K, Sol (g0 :: tail) w K := by
  have hA0 := hA
  have hlast := last_fst g0 tail e he
  simp only [List.map_cons, WulffPolyAngles] at hA
  obtain ⟨hgaps, s1, s2⟩ := hA
  rw [hlast] at s1 s2
  have hg : WulffPolyGaps ((e.1 - 2 * π) :: g0.1 :: (tail.map Prod.fst ++ [g0.1 + 2 * π])) := by
    have h2 := gaps_snoc (g0.1 + 2 * π) g0.1 _ hgaps (by rw [hlast]; linarith)
      (by rw [hlast]; linarith)
    show ((e.1 - 2 * π) < g0.1 ∧ g0.1 - (e.1 - 2 * π) < π) ∧ _
    exact ⟨⟨by linarith, by linarith⟩, h2⟩
  obtain ⟨m1, m2, m3, m4⟩ :=
    walk_spec (g0.1 + 2 * π, g0.2) tail (e.1 - 2 * π, e.2) g0 e hg hgood he
  rw [vtx_period e g0] at m4
  have hY : wulffPolyYSum (walk (g0.1 + 2 * π, g0.2) (e.1 - 2 * π, e.2) (g0 :: tail)) = 0 := by
    simpa using congrArg (· - vtx (e.1 - 2 * π, e.2) g0) m4
  have hmem : ∀ k ∈ walk (g0.1 + 2 * π, g0.2) (e.1 - 2 * π, e.2) (g0 :: tail),
      (k.1, k.2.1) ∈ g0 :: tail := fun k hk => by
    rw [← m1]; exact List.mem_map.mpr ⟨k, hk, rfl⟩
  refine ⟨vtx (e.1 - 2 * π, e.2) g0, _, m1, m2, ?_, hY, ?_⟩
  · by_contra hcon
    push Not at hcon
    have hc := walkAll_const _ _ (fun k hk => le_antisymm (hcon k hk) (m2 k hk)) m3
    refine no_common_vertex (g0 :: tail) hA0 hγ (vtx (e.1 - 2 * π, e.2) g0) ?_
    intro g hg
    rw [← m1] at hg
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
    exact hc k hk
  · refine walkAll_imp _ _ (fun h k hk hh => ?_) m3
    have hh' : h = k.2.1 := hh
    have hpos := hγ _ (hmem k hk)
    refine ⟨?_, le_of_eq hh', fun _ => hh', fun p hp => ?_⟩
    · rw [hh']; exact hpos.le
    · rw [hh']; exact hp (k.1, k.2.1) (hmem k hk)

/-! ### Dropping a redundant facet, cyclic relabelling -/

private theorem rel_mono {S S' : Set (ℝ × ℝ)} (hsub : ∀ p ∈ S, p ∈ S') {h : ℝ}
    {k : ℝ × ℝ × ℝ} (hr : rel S' h k) : rel S h k :=
  ⟨hr.1, hr.2.1, hr.2.2.1, fun p hp => hr.2.2.2 p (hsub p hp)⟩

private theorem sol_insert (pre post : List (ℝ × ℝ)) (a b c : ℝ × ℝ)
    (hab : a.1 < b.1) (hbc : b.1 < c.1) (hca : c.1 - a.1 < π) (hbad : slack a b c < 0)
    (w : ℝ × ℝ) (K' : List (ℝ × ℝ × ℝ)) (hS : Sol (pre ++ a :: c :: post) w K') :
    ∃ w K, Sol (pre ++ a :: b :: c :: post) w K := by
  obtain ⟨hmap, hnn, hpos, hY, hW⟩ := hS
  obtain ⟨K1, K2, rfl, h1, h2⟩ := List.map_eq_append_iff.mp hmap
  obtain ⟨ka, K3, rfl, hka, h3⟩ := List.map_eq_cons_iff.mp h2
  obtain ⟨kc, K4, rfl, hkc, h4⟩ := List.map_eq_cons_iff.mp h3
  have ka1 : ka.1 = a.1 := congrArg Prod.fst hka
  have ka2 : ka.2.1 = a.2 := congrArg Prod.snd hka
  have kc1 : kc.1 = c.1 := congrArg Prod.fst hkc
  have kc2 : kc.2.1 = c.2 := congrArg Prod.snd hkc
  have hsubS : ∀ p ∈ wulffTensionSet (pre ++ a :: b :: c :: post),
      p ∈ wulffTensionSet (pre ++ a :: c :: post) := by
    intro p hp
    simp only [wulffTensionSet, Set.mem_ofPred_eq] at hp ⊢
    intro g hg
    exact hp g (by simp only [List.mem_append, List.mem_cons] at hg ⊢; tauto)
  rw [walkAll_append] at hW
  obtain ⟨hW1, hWa, hWc, hW4⟩ := hW
  obtain ⟨a0, a1, -, a3⟩ := id hWa
  obtain ⟨c0, c1, -, c3⟩ := id hWc
  simp only [ka1, ka2] at a0 a1 a3
  simp only [kc1, kc2, ka1] at c0 c1 c3
  have sca : 0 < sin (c.1 - a.1) := sin_pos_of_pos_of_lt_pi (by linarith) hca
  have scb : 0 < sin (c.1 - b.1) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have sba : 0 < sin (b.1 - a.1) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hb := cross_comb (w + wulffPolyYSum K1 + ka.2.2 • wulffPolyDir a.1) a.1 b.1 c.1
  rw [cross_along] at hb
  simp only [slack] at hbad
  refine ⟨w, K1 ++ ka :: (b.1, b.2, 0) :: kc :: K4, ?_, ?_, ?_, ?_, ?_⟩
  · simp [h1, h4, ka1, ka2, kc1, kc2]
  · intro k hk
    simp only [List.mem_append, List.mem_cons] at hk
    rcases hk with hk | rfl | rfl | rfl | hk
    · exact hnn k (by simp [hk])
    · exact hnn _ (by simp)
    · exact le_refl _
    · exact hnn _ (by simp)
    · exact hnn k (by simp [hk])
  · obtain ⟨k, hk, hk0⟩ := hpos
    refine ⟨k, ?_, hk0⟩
    simp only [List.mem_append, List.mem_cons] at hk ⊢
    tauto
  · have e : wulffPolyYSum (K1 ++ ka :: (b.1, b.2, 0) :: kc :: K4) =
        wulffPolyYSum (K1 ++ ka :: kc :: K4) := by
      simp only [ysum_append', ysum_cons', zero_smul, zero_add]
    rw [e]; exact hY
  · rw [walkAll_append]
    refine ⟨walkAll_imp _ _ (fun h k _ hr => rel_mono hsubS hr) hW1, ?_⟩
    simp only [walkAll, zero_smul, add_zero]
    refine ⟨rel_mono hsubS hWa, ⟨?_, ?_, fun h => absurd h (lt_irrefl 0), fun p hp => ?_⟩,
      rel_mono hsubS hWc, walkAll_imp _ _ (fun h k _ hr => rel_mono hsubS hr) hW4⟩
    · rw [ka1]
      nlinarith [mul_nonneg scb.le a0, mul_nonneg sba.le c0]
    · dsimp only
      rw [ka1]
      nlinarith [mul_le_mul_of_nonneg_left a1 scb.le, mul_le_mul_of_nonneg_left c1 sba.le]
    · dsimp only
      rw [ka1]
      have hp' := hsubS p hp
      have kp := cross_comb p a.1 b.1 c.1
      have pa := a3 p hp'
      have pc := c3 p hp'
      nlinarith [mul_le_mul_of_nonneg_left pa scb.le, mul_le_mul_of_nonneg_left pc sba.le]

private theorem sol_rotate (g0 : ℝ × ℝ) (tail : List (ℝ × ℝ)) (w : ℝ × ℝ)
    (K : List (ℝ × ℝ × ℝ)) (hS : Sol (tail ++ [(g0.1 + 2 * π, g0.2)]) w K) :
    ∃ w K, Sol (g0 :: tail) w K := by
  obtain ⟨hmap, hnn, hpos, hY, hW⟩ := hS
  obtain ⟨K1, K2, rfl, h1, h2⟩ := List.map_eq_append_iff.mp hmap
  obtain ⟨kl, rfl, hkl⟩ := List.map_eq_singleton_iff.mp h2
  have hk1 : kl.1 = g0.1 + 2 * π := congrArg Prod.fst hkl
  have hk2 : kl.2.1 = g0.2 := congrArg Prod.snd hkl
  have hd : wulffPolyDir kl.1 = wulffPolyDir g0.1 := by rw [hk1, dir_two_pi]
  have hset : wulffTensionSet (tail ++ [(g0.1 + 2 * π, g0.2)]) = wulffTensionSet (g0 :: tail) := by
    ext p
    simp only [wulffTensionSet, Set.mem_ofPred_eq]
    constructor
    · intro hp g hg
      rcases List.mem_cons.mp hg with hg | hg
      · rw [hg]
        have := hp (g0.1 + 2 * π, g0.2) (by simp)
        dsimp only at this
        rwa [dir_two_pi] at this
      · exact hp g (by simp [hg])
    · intro hp g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact hp g (List.mem_cons_of_mem _ hg)
      · rw [List.mem_singleton] at hg
        subst hg
        dsimp only
        rw [dir_two_pi]
        exact hp g0 (by simp)
  rw [hset, walkAll_append] at hW
  obtain ⟨hW1, ⟨r0, r1, r2, r3⟩, -⟩ := hW
  rw [hd] at r0 r1 r2 r3
  rw [hk2] at r1 r2
  have hY' := hY
  rw [ysum_append', ysum_cons', ysum_nil', add_zero, hd] at hY'
  have hclose : w + wulffPolyYSum K1 + kl.2.2 • wulffPolyDir g0.1 = w := by
    rw [add_assoc, hY', add_zero]
  refine ⟨w + wulffPolyYSum K1, (g0.1, g0.2, kl.2.2) :: K1, ?_, ?_, ?_, ?_, ?_⟩
  · simp [h1]
  · intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact hnn kl (by simp)
    · exact hnn k (by simp [hk])
  · obtain ⟨k, hk, hk0⟩ := hpos
    rcases List.mem_append.mp hk with hk | hk
    · exact ⟨k, List.mem_cons_of_mem _ hk, hk0⟩
    · rw [List.mem_singleton] at hk
      exact ⟨(g0.1, g0.2, kl.2.2), by simp, by rw [← hk]; exact hk0⟩
  · rw [ysum_cons']
    dsimp only
    rw [add_comm]
    exact hY'
  · simp only [walkAll]
    refine ⟨⟨r0, r1, r2, r3⟩, ?_⟩
    rw [hclose]
    exact hW1

/-! ### Existence -/

private theorem exists_sol : ∀ (n : ℕ) (G : List (ℝ × ℝ)), G.length ≤ n →
    WulffPolyAngles (G.map Prod.fst) → (∀ g ∈ G, 0 < g.2) → ∃ w K, Sol G w K := by
  intro n
  induction n with
  | zero =>
    intro G hlen hA _
    have := angles_len hA
    simp at this
    omega
  | succ n ih =>
    have hInt : ∀ (pre post : List (ℝ × ℝ)) (a b c : ℝ × ℝ),
        (pre ++ a :: b :: c :: post).length ≤ n + 1 →
        WulffPolyAngles ((pre ++ a :: b :: c :: post).map Prod.fst) →
        (∀ g ∈ pre ++ a :: b :: c :: post, 0 < g.2) → slack a b c < 0 →
        ∃ w K, Sol (pre ++ a :: b :: c :: post) w K := by
      intro pre post a b c hl hA hγ hbad
      have h0 := angles_gaps hA
      simp only [List.map_append, List.map_cons] at h0
      obtain ⟨⟨hab, gab⟩, ⟨hbc, gbc⟩, -⟩ := gaps_suffix _ _ h0
      have hspan := angles_span hA a.1 (List.mem_map.mpr ⟨a, by simp, rfl⟩) c.1
        (List.mem_map.mpr ⟨c, by simp, rfl⟩)
      have ha := hγ a (by simp)
      have hb := hγ b (by simp)
      have hc := hγ c (by simp)
      have hca : c.1 - a.1 < π := by
        by_contra hcon
        push Not at hcon
        have h1 : sin (c.1 - a.1) ≤ 0 := by
          have : 0 ≤ sin (c.1 - a.1 - π) :=
            sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
          rw [sin_sub_pi] at this; linarith
        have h2 : 0 < sin (c.1 - b.1) := sin_pos_of_pos_of_lt_pi (by linarith) gbc
        have h3 : 0 < sin (b.1 - a.1) := sin_pos_of_pos_of_lt_pi (by linarith) gab
        simp only [slack] at hbad
        nlinarith [mul_pos ha h2, mul_pos hc h3, mul_le_mul_of_nonneg_left h1 hb.le]
      obtain ⟨w, K', hS⟩ := ih (pre ++ a :: c :: post) (by simp at hl ⊢; omega)
        (angles_drop pre post a b c hA hca)
        (fun g hg => hγ g (by simp only [List.mem_append, List.mem_cons] at hg ⊢; tauto))
      exact sol_insert pre post a b c hab hbc hca hbad w K' hS
    intro G hlen hA hγ
    obtain ⟨g0, tail, rfl⟩ : ∃ g0 tail, G = g0 :: tail := by
      rcases G with _ | ⟨g0, tail⟩
      · exact (hA : False).elim
      · exact ⟨g0, tail, rfl⟩
    rcases hlast : (g0 :: tail).getLast? with _ | e
    · simp at hlast
    by_cases hI : ∃ pre a b c post, g0 :: tail = pre ++ a :: b :: c :: post ∧ slack a b c < 0
    · obtain ⟨pre, a, b, c, post, hEq, hbad⟩ := hI
      rw [hEq] at hlen hA hγ ⊢
      exact hInt pre post a b c hlen hA hγ hbad
    by_cases hE : ∃ pre a b, g0 :: tail = pre ++ [a, b] ∧ slack a b (g0.1 + 2 * π, g0.2) < 0
    · obtain ⟨pre, a, b, hEq, hbad⟩ := hE
      rcases List.cons_eq_append_iff.mp hEq with ⟨-, h2⟩ | ⟨pre', -, htail⟩
      · have := angles_len hA
        rw [← h2] at this
        simp at this
      · subst htail
        have el : pre' ++ a :: b :: [(g0.1 + 2 * π, g0.2)] =
            pre' ++ [a, b] ++ [(g0.1 + 2 * π, g0.2)] := by simp
        have hγ' : ∀ g ∈ pre' ++ a :: b :: [(g0.1 + 2 * π, g0.2)], 0 < g.2 := by
          intro g hg
          rw [el, List.mem_append] at hg
          rcases hg with hg | hg
          · exact hγ g (List.mem_cons_of_mem _ hg)
          · rw [List.mem_singleton] at hg
            subst hg
            exact hγ g0 (by simp)
        obtain ⟨w, K, hS⟩ := hInt pre' [] a b (g0.1 + 2 * π, g0.2)
          (by simp at hlen ⊢; omega) (by rw [el]; exact angles_rotate g0 _ hA) hγ' hbad
        rw [el] at hS
        exact sol_rotate g0 _ w K hS
    by_cases h0 : ∃ b c post, g0 :: tail = b :: c :: post ∧ slack (e.1 - 2 * π, e.2) b c < 0
    · obtain ⟨b, c, post, hEq, hbad⟩ := h0
      rcases List.eq_nil_or_concat post with rfl | ⟨post', x, rfl⟩
      · have := angles_len hA
        rw [hEq] at this
        simp at this
      · rw [List.concat_eq_append] at hEq
        have hx : x = e := by
          rw [hEq, List.getLast?_cons_cons, ← List.cons_append, List.getLast?_concat] at hlast
          exact Option.some.inj hlast
        rw [← hx] at hbad
        obtain ⟨hb0, htl⟩ := List.cons.inj hEq
        rw [← hb0] at hbad
        subst htl
        have el : post' ++ x :: (g0.1 + 2 * π, g0.2) :: [(c.1 + 2 * π, c.2)] =
            post' ++ [x] ++ [(g0.1 + 2 * π, g0.2)] ++ [(c.1 + 2 * π, c.2)] := by simp
        have hA2 : WulffPolyAngles ((post' ++ [x] ++ [(g0.1 + 2 * π, g0.2)] ++
            [(c.1 + 2 * π, c.2)]).map Prod.fst) :=
          angles_rotate c _ (angles_rotate g0 (c :: (post' ++ [x])) hA)
        have hγ' : ∀ g ∈ post' ++ x :: (g0.1 + 2 * π, g0.2) :: [(c.1 + 2 * π, c.2)],
            0 < g.2 := by
          intro g hg
          rw [el] at hg
          simp only [List.mem_append, List.mem_singleton] at hg
          rcases hg with ((hg | hg) | hg) | hg
          · exact hγ g (by simp [hg])
          · rw [hg]; exact hγ x (by simp)
          · rw [hg]; exact hγ g0 (by simp)
          · rw [hg]; exact hγ c (by simp)
        obtain ⟨w, K, hS⟩ := hInt post' [] x (g0.1 + 2 * π, g0.2) (c.1 + 2 * π, c.2)
          (by simp at hlen ⊢; omega) (by rw [el]; exact hA2) hγ'
          (by rw [slack_period]; exact hbad)
        rw [el] at hS
        obtain ⟨w', K', hS'⟩ := sol_rotate c _ w K hS
        exact sol_rotate g0 (c :: (post' ++ [x])) w' K' hS'
    push Not at hI hE h0
    refine sol_direct g0 tail e hlast hA hγ
      (goodW_of (g0.1 + 2 * π, g0.2) (g0 :: tail) (e.1 - 2 * π, e.2) h0 hI ?_)
    intro pre a b hEq
    rcases pre with _ | ⟨y, pre⟩
    · have hl := angles_len hA
      simp only [List.nil_append, List.cons.injEq] at hEq
      obtain ⟨-, -, rfl⟩ := hEq
      simp at hl
    · simp only [List.cons_append, List.cons.injEq] at hEq
      exact hE pre a b hEq.2

/-! ### Polygon properties -/

private theorem edgesY_diag (T : List (ℝ × ℝ × ℝ)) :
    wulffPolyEdgesY T = wulffPolyEdgesX (wulffPolyDiagY T) := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    simp only [wulffPolyEdgesY, wulffPolyEdgesX, wulffPolyDiagY, List.map_cons] at ih ⊢
    rw [ih]

private theorem xsum_diagY' (T : List (ℝ × ℝ × ℝ)) :
    wulffPolyXSum (wulffPolyDiagY T) = wulffPolyYSum T := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    simp only [wulffPolyDiagY, wulffPolyXSum, wulffPolyYSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

private theorem ysum_diagY' (T : List (ℝ × ℝ × ℝ)) :
    wulffPolyYSum (wulffPolyDiagY T) = wulffPolyYSum T := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    simp only [wulffPolyDiagY, wulffPolyYSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

private theorem diagX_diagY' (T : List (ℝ × ℝ × ℝ)) :
    wulffPolyDiagX (wulffPolyDiagY T) = wulffPolyDiagY T := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    simp only [wulffPolyDiagX, wulffPolyDiagY, List.map_cons] at ih ⊢
    rw [ih]

private theorem energy_diagY_pos (S : Set (ℝ × ℝ)) : ∀ (w : ℝ × ℝ) (K : List (ℝ × ℝ × ℝ)),
    walkAll (rel S) w K → (∀ k ∈ K, 0 ≤ k.2.2) →
    0 ≤ wulffPolyEnergy w (wulffPolyDiagY K) ∧
      ((∃ k ∈ K, 0 < k.2.2 ∧ 0 < k.2.1) → 0 < wulffPolyEnergy w (wulffPolyDiagY K))
  | w, [], _, _ => by simp [wulffPolyEnergy, wulffPolySupport, wulffPolyDiagY]
  | w, k :: K, hW, hnn => by
    have hd : wulffPolyDiagY (k :: K) = (k.1, k.2.2, k.2.2) :: wulffPolyDiagY K := rfl
    rw [hd, energy_cons']
    dsimp only
    obtain ⟨⟨h0, -, hact, -⟩, hW'⟩ := hW
    have ih := energy_diagY_pos S _ K hW' (fun k' hk' => hnn k' (by simp [hk']))
    have hy := hnn k (by simp)
    have t1 : 0 ≤ wulffPolyCross w (wulffPolyDir k.1) * k.2.2 := mul_nonneg h0 hy
    refine ⟨add_nonneg t1 ih.1, ?_⟩
    rintro ⟨k', hk', hy', hγ'⟩
    rcases List.mem_cons.mp hk' with hkk | hk'
    · rw [hkk] at hy' hγ'
      have e := hact hy'
      have : 0 < wulffPolyCross w (wulffPolyDir k.1) := by rw [e]; exact hγ'
      exact add_pos_of_pos_of_nonneg (mul_pos this hy') ih.1
    · exact add_pos_of_nonneg_of_pos t1 (ih.2 ⟨k', hk', hy', hγ'⟩)

private theorem area_pos (S : Set (ℝ × ℝ)) (w : ℝ × ℝ) (K : List (ℝ × ℝ × ℝ))
    (hY : wulffPolyYSum K = 0) (hW : walkAll (rel S) w K) (hnn : ∀ k ∈ K, 0 ≤ k.2.2)
    (hpos : ∃ k ∈ K, 0 < k.2.2 ∧ 0 < k.2.1) :
    0 < wulffPolyShoelace w (wulffPolyEdgesY K) := by
  have hXd : wulffPolyXSum (wulffPolyDiagY K) = 0 := (xsum_diagY' K).trans hY
  have hYd : wulffPolyYSum (wulffPolyDiagY K) = 0 := (ysum_diagY' K).trans hY
  rw [edgesY_diag, wulffPolyShoelace_eq_mixed w _ hXd, diagX_diagY',
    ← wulffPolyEnergy_eq_mixed w _ hXd hYd]
  exact (energy_diagY_pos S w K hW hnn).2 hpos

private theorem tension_convex (G : List (ℝ × ℝ)) : Convex ℝ (wulffTensionSet G) := by
  intro x hx y hy s t hs ht hst
  simp only [wulffTensionSet, Set.mem_ofPred_eq] at hx hy ⊢
  intro g hg
  have h1 := hx g hg
  have h2 := hy g hg
  have e : g.2 = s * g.2 + t * g.2 := by rw [← add_mul, hst, one_mul]
  simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at h1 h2 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h1 hs, mul_le_mul_of_nonneg_left h2 ht]

private theorem tension_interior (G : List (ℝ × ℝ)) (hγ : ∀ g ∈ G, 0 < g.2) :
    (0 : ℝ × ℝ) ∈ interior (wulffTensionSet G) := by
  rw [mem_interior_iff_mem_nhds]
  induction G with
  | nil => simp [wulffTensionSet]
  | cons g G ih =>
    have e : wulffTensionSet (g :: G) =
        {p | wulffPolyCross p (wulffPolyDir g.1) ≤ g.2} ∩ wulffTensionSet G := by
      ext p; simp [wulffTensionSet]
    rw [e]
    refine Filter.inter_mem ?_ (ih fun g' hg' => hγ g' (by simp [hg']))
    have hc : Continuous fun p : ℝ × ℝ => wulffPolyCross p (wulffPolyDir g.1) := by
      unfold wulffPolyCross; fun_prop
    have hopen : IsOpen {p : ℝ × ℝ | wulffPolyCross p (wulffPolyDir g.1) < g.2} :=
      isOpen_lt hc continuous_const
    have h0 : (0 : ℝ × ℝ) ∈ {p : ℝ × ℝ | wulffPolyCross p (wulffPolyDir g.1) < g.2} := by
      simp only [Set.mem_ofPred_eq, wulffPolyCross, Prod.fst_zero, Prod.snd_zero, zero_mul,
        sub_zero]
      exact hγ g (by simp)
    exact Filter.mem_of_superset (hopen.mem_nhds h0)
      (fun p (hp : wulffPolyCross p (wulffPolyDir g.1) < g.2) =>
        show wulffPolyCross p (wulffPolyDir g.1) ≤ g.2 from le_of_lt hp)

private theorem tension_dir_le (g0 : ℝ × ℝ) (tail : List (ℝ × ℝ))
    (hA : WulffPolyAngles ((g0 :: tail).map Prod.fst)) (t : ℝ) (ht1 : g0.1 ≤ t)
    (ht2 : t < g0.1 + 2 * π) :
    ∃ M, ∀ p ∈ wulffTensionSet (g0 :: tail), wulffPolyCross p (wulffPolyDir t) ≤ M := by
  simp only [List.map_cons, WulffPolyAngles] at hA
  obtain ⟨hgaps, s1, s2⟩ := hA
  have hg := gaps_snoc (g0.1 + 2 * π) g0.1 _ hgaps (by linarith) (by linarith)
  obtain ⟨b, hb, c, hc, hbt, htc, hcb⟩ :=
    bracket t g0.1 _ hg ht1 (by rw [last_append]; exact ht2)
  have hent : ∀ x ∈ g0.1 :: (tail.map Prod.fst ++ [g0.1 + 2 * π]), ∃ g ∈ g0 :: tail,
      wulffPolyDir x = wulffPolyDir g.1 := by
    intro x hx
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | ⟨g, hg, rfl⟩ | rfl
    · exact ⟨g0, by simp, rfl⟩
    · exact ⟨g, by simp [hg], rfl⟩
    · exact ⟨g0, by simp, dir_two_pi _⟩
  obtain ⟨gb, hgb, hdb⟩ := hent b hb
  obtain ⟨gc, hgc, hdc⟩ := hent c hc
  have hs : 0 < sin (c - b) := sin_pos_of_pos_of_lt_pi (by linarith) hcb
  have h1 : 0 ≤ sin (c - t) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h2 : 0 ≤ sin (t - b) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  refine ⟨(sin (c - t) * gb.2 + sin (t - b) * gc.2) / sin (c - b), fun p hp => ?_⟩
  rw [le_div_iff₀ hs]
  have key := cross_comb p b t c
  rw [hdb, hdc] at key
  have pb := hp gb hgb
  have pc := hp gc hgc
  nlinarith [mul_le_mul_of_nonneg_left pb h1, mul_le_mul_of_nonneg_left pc h2]

private theorem abs_comb_le (u v s c : ℝ) (hs : |s| ≤ 1) (hc : |c| ≤ 1) :
    |u * s + v * c| ≤ |u| + |v| := by
  calc |u * s + v * c| ≤ |u * s| + |v * c| := abs_add_le _ _
    _ = |u| * |s| + |v| * |c| := by rw [abs_mul, abs_mul]
    _ ≤ |u| * 1 + |v| * 1 := by gcongr
    _ = |u| + |v| := by ring

private theorem tension_bounded (G : List (ℝ × ℝ)) (hA : WulffPolyAngles (G.map Prod.fst)) :
    Bornology.IsBounded (wulffTensionSet G) := by
  rcases G with _ | ⟨g0, tail⟩
  · exact (hA : False).elim
  have hp := pi_pos
  obtain ⟨M1, hM1⟩ := tension_dir_le g0 tail hA g0.1 le_rfl (by linarith)
  obtain ⟨M2, hM2⟩ := tension_dir_le g0 tail hA (g0.1 + π / 2) (by linarith) (by linarith)
  obtain ⟨M3, hM3⟩ := tension_dir_le g0 tail hA (g0.1 + π) (by linarith) (by linarith)
  obtain ⟨M4, hM4⟩ := tension_dir_le g0 tail hA (g0.1 + π / 2 + π) (by linarith) (by linarith)
  rw [isBounded_iff_forall_norm_le]
  refine ⟨(|M1| + |M3|) + (|M2| + |M4|), fun p hp => ?_⟩
  have e1 := hM1 p hp
  have e2 := hM2 p hp
  have e3 := hM3 p hp
  have e4 := hM4 p hp
  simp only [wulffPolyCross, wulffPolyDir, sin_add_pi, cos_add_pi, sin_add_pi_div_two,
    cos_add_pi_div_two] at e1 e2 e3 e4
  have hX : |p.1 * sin g0.1 - p.2 * cos g0.1| ≤ |M1| + |M3| := by
    rw [abs_le]; constructor <;>
      nlinarith [le_abs_self M1, le_abs_self M3, abs_nonneg M1, abs_nonneg M3]
  have hY : |p.1 * cos g0.1 + p.2 * sin g0.1| ≤ |M2| + |M4| := by
    rw [abs_le]; constructor <;>
      nlinarith [le_abs_self M2, le_abs_self M4, abs_nonneg M2, abs_nonneg M4]
  have q1 : p.1 = (p.1 * sin g0.1 - p.2 * cos g0.1) * sin g0.1 +
      (p.1 * cos g0.1 + p.2 * sin g0.1) * cos g0.1 := by
    linear_combination (-p.1) * sin_sq_add_cos_sq g0.1
  have q2 : p.2 = -(p.1 * sin g0.1 - p.2 * cos g0.1) * cos g0.1 +
      (p.1 * cos g0.1 + p.2 * sin g0.1) * sin g0.1 := by
    linear_combination (-p.2) * sin_sq_add_cos_sq g0.1
  rw [norm_prod_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  constructor
  · rw [q1]
    refine (abs_comb_le _ _ _ _ (abs_sin_le_one _) (abs_cos_le_one _)).trans ?_
    linarith
  · rw [q2]
    refine (abs_comb_le _ _ _ _ (abs_cos_le_one _) (abs_sin_le_one _)).trans ?_
    rw [abs_neg]
    linarith

/-- **Wulff shape for prescribed tensions.** For admissible facet angles and tensions `γᵢ > 0`,
the Wulff set `W = {p : ⟨p, nᵢ⟩ ≤ γᵢ}` is convex, bounded, with `0` in its interior, and there is a
closed polygon with nonnegative edge lengths on the same directions and positive area whose support
numbers `hᵢ` satisfy `0 ≤ hᵢ ≤ γᵢ`, `hᵢ = γᵢ` on facets of positive length, and
`W = {p : ⟨p, nᵢ⟩ ≤ hᵢ}`. -/
theorem wulff_tension_shape (G : List (ℝ × ℝ)) (hA : WulffPolyAngles (G.map Prod.fst))
    (hγ : ∀ g ∈ G, 0 < g.2) :
    Convex ℝ (wulffTensionSet G) ∧ Bornology.IsBounded (wulffTensionSet G) ∧
      (0 : ℝ × ℝ) ∈ interior (wulffTensionSet G) ∧
      ∃ (w : ℝ × ℝ) (K : List (ℝ × ℝ × ℝ)),
        K.map (fun k => (k.1, k.2.1)) = G ∧ (∀ k ∈ K, 0 ≤ k.2.2) ∧ wulffPolyYSum K = 0 ∧
        0 < wulffPolyShoelace w (wulffPolyEdgesY K) ∧
        List.Forall₂ (fun h k => 0 ≤ h ∧ h ≤ k.2.1 ∧ (0 < k.2.2 → h = k.2.1))
          (wulffPolySupport w K) K ∧
        ∀ p : ℝ × ℝ, p ∈ wulffTensionSet G ↔
          List.Forall₂ (fun h k => wulffPolyCross p (wulffPolyDir k.1) ≤ h)
            (wulffPolySupport w K) K := by
  refine ⟨tension_convex G, tension_bounded G hA, tension_interior G hγ, ?_⟩
  obtain ⟨w, K, hmap, hnn, hpos, hY, hW⟩ := exists_sol G.length G le_rfl hA hγ
  have hmem : ∀ k ∈ K, (k.1, k.2.1) ∈ G := fun k hk => by
    rw [← hmap]; exact List.mem_map.mpr ⟨k, hk, rfl⟩
  refine ⟨w, K, hmap, hnn, hY, ?_, ?_, fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · obtain ⟨k, hk, hk0⟩ := hpos
    exact area_pos _ w K hY hW hnn ⟨k, hk, hk0, hγ _ (hmem k hk)⟩
  · rw [← walkAll_iff]
    exact walkAll_imp w K (fun h k _ hr => ⟨hr.1, hr.2.1, hr.2.2.1⟩) hW
  · rw [← walkAll_iff]
    exact walkAll_imp w K (fun h k _ hr => hr.2.2.2 p hp) hW
  · rw [← walkAll_iff] at hp
    show ∀ g ∈ G, wulffPolyCross p (wulffPolyDir g.1) ≤ g.2
    intro g hg
    rw [← hmap] at hg
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
    obtain ⟨h, h1, h2⟩ := walkAll_exists w K (walkAll_and w K hp hW) k hk
    exact h1.trans h2.2.1

/-! ### Minimality for prescribed tensions -/

private theorem pair_cons (k : ℝ × ℝ × ℝ) (K : List (ℝ × ℝ × ℝ)) (x : ℝ) (X : List ℝ) :
    wulffTensionPair (k :: K) (x :: X) = (k.1, x, k.2.2) :: wulffTensionPair K X := rfl

private theorem tenergy_cons (k : ℝ × ℝ × ℝ) (K : List (ℝ × ℝ × ℝ)) (x : ℝ) (X : List ℝ) :
    wulffTensionEnergy (k :: K) (x :: X) = k.2.1 * x + wulffTensionEnergy K X := by
  simp [wulffTensionEnergy]

private theorem pair_facts : ∀ (K : List (ℝ × ℝ × ℝ)) (X : List ℝ), X.length = K.length →
    (wulffTensionPair K X).map Prod.fst = K.map Prod.fst ∧
    wulffPolyDiagY (wulffTensionPair K X) = wulffPolyDiagY K ∧
    wulffPolyEdgesY (wulffTensionPair K X) = wulffPolyEdgesY K ∧
    wulffPolyYSum (wulffTensionPair K X) = wulffPolyYSum K ∧
    (∀ w, wulffPolySupport w (wulffTensionPair K X) = wulffPolySupport w K) ∧
    (∀ t ∈ wulffTensionPair K X, t.2.1 ∈ X)
  | [], [], _ => ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun t ht => by simp [wulffTensionPair] at ht⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | k :: K, x :: X, h => by
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := pair_facts K X (by simpa using h)
    rw [pair_cons]
    refine ⟨by simp [f1], ?_, ?_, by rw [ysum_cons', ysum_cons', f4], fun w => ?_, fun t ht => ?_⟩
    · simp only [wulffPolyDiagY, List.map_cons] at f2 ⊢; rw [f2]
    · simp only [wulffPolyEdgesY, List.map_cons] at f3 ⊢; rw [f3]
    · rw [supp_cons', supp_cons', f5]
    · rcases List.mem_cons.mp ht with rfl | ht
      · simp
      · exact List.mem_cons_of_mem _ (f6 t ht)

private theorem energy_le_tension : ∀ (w : ℝ × ℝ) (K : List (ℝ × ℝ × ℝ)) (X : List ℝ),
    X.length = K.length → (∀ x ∈ X, 0 ≤ x) → walkAll (fun h k => h ≤ k.2.1) w K →
    wulffPolyEnergy w (wulffTensionPair K X) ≤ wulffTensionEnergy K X
  | _, [], [], _, _, _ => by
    simp [wulffTensionPair, wulffTensionEnergy, wulffPolyEnergy, wulffPolySupport]
  | _, [], _ :: _, h, _, _ => by simp at h
  | _, _ :: _, [], h, _, _ => by simp at h
  | w, k :: K, x :: X, h, hx, hW => by
    rw [pair_cons, energy_cons', tenergy_cons]
    dsimp only
    have ih := energy_le_tension (w + k.2.2 • wulffPolyDir k.1) K X (by simpa using h)
      (fun y hy => hx y (by simp [hy])) hW.2
    have h1 : wulffPolyCross w (wulffPolyDir k.1) * x ≤ k.2.1 * x :=
      mul_le_mul_of_nonneg_right hW.1 (hx x (by simp))
    linarith

private theorem tension_le_energy : ∀ (w : ℝ × ℝ) (K : List (ℝ × ℝ × ℝ)),
    walkAll (fun h k => h ≤ k.2.1 ∧ (0 < k.2.2 → h = k.2.1)) w K →
    wulffTensionEnergy K (K.map fun k => k.2.2) ≤ wulffPolyEnergy w (wulffPolyDiagY K)
  | _, [], _ => by simp [wulffTensionEnergy, wulffPolyEnergy, wulffPolySupport, wulffPolyDiagY]
  | w, k :: K, hW => by
    have hd : wulffPolyDiagY (k :: K) = (k.1, k.2.2, k.2.2) :: wulffPolyDiagY K := rfl
    rw [List.map_cons, tenergy_cons, hd, energy_cons']
    dsimp only
    have ih := tension_le_energy (w + k.2.2 • wulffPolyDir k.1) K hW.2
    obtain ⟨hle, hact⟩ := hW.1
    have h1 : k.2.1 * k.2.2 ≤ wulffPolyCross w (wulffPolyDir k.1) * k.2.2 := by
      by_cases hy : 0 < k.2.2
      · exact (congrArg (· * k.2.2) (hact hy)).symm.le
      · push Not at hy
        nlinarith
    linarith

private theorem forall₂_left {R : ℝ → ℝ × ℝ × ℝ → Prop} {l1 : List ℝ}
    {l2 : List (ℝ × ℝ × ℝ)} (h : List.Forall₂ R l1 l2) : ∀ a ∈ l1, ∃ b, R a b := by
  induction h with
  | nil => intro a ha; simp at ha
  | cons hab _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, hab⟩
    · exact ih a ha

/-- **The Wulff polygon minimizes the crystalline energy for its tensions.** Let `K` list
`(φᵢ, γᵢ, yᵢ)` for a closed polygon `W` of positive area whose support numbers `hᵢ` satisfy
`0 ≤ hᵢ ≤ γᵢ` with equality on facets of positive length (as produced by `wulff_tension_shape`).
Every convex polygon with edge lengths `xᵢ ≥ 0` on the same directions and the same area has
crystalline energy `∑ γᵢ xᵢ` at least `∑ γᵢ yᵢ`. -/
theorem wulff_tension_minimizes (v w : ℝ × ℝ) (K : List (ℝ × ℝ × ℝ)) (X : List ℝ)
    (hA : WulffPolyAngles (K.map Prod.fst)) (hlen : X.length = K.length)
    (hY : wulffPolyYSum K = 0) (hX : wulffPolyXSum (wulffTensionPair K X) = 0)
    (hW : 0 < wulffPolyShoelace w (wulffPolyEdgesY K))
    (hArea : wulffPolyShoelace v (wulffPolyEdgesX (wulffTensionPair K X)) =
      wulffPolyShoelace w (wulffPolyEdgesY K))
    (hx : ∀ x ∈ X, 0 ≤ x)
    (hK : List.Forall₂ (fun h k => 0 ≤ h ∧ h ≤ k.2.1 ∧ (0 < k.2.2 → h = k.2.1))
      (wulffPolySupport w K) K) :
    wulffTensionEnergy K (K.map fun k => k.2.2) ≤ wulffTensionEnergy K X := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := pair_facts K X hlen
  have hWK := (walkAll_iff _ w K).mpr hK
  have hmin := wulff_polygon_minimizes v w w (wulffTensionPair K X) (by rw [f1]; exact hA) hX
    (by rw [f4]; exact hY) (by rw [f3]; exact hW) (by rw [f3]; exact hArea)
    (fun t ht => hx _ (f6 t ht))
    (by rw [f5]; intro g hg; obtain ⟨k, hk⟩ := forall₂_left hK g hg; exact hk.1)
  rw [f2] at hmin
  have h1 := tension_le_energy w K (walkAll_imp w K (fun h k _ hr => hr.2) hWK)
  have h2 := energy_le_tension w K X hlen hx (walkAll_imp w K (fun h k _ hr => hr.2.1) hWK)
  linarith

end Coelestis.Surface
