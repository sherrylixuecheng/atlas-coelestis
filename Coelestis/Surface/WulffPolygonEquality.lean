import Coelestis.Surface.WulffTensionShape

/-!
# SF-09 · Equality case of the polygonal Minkowski inequality; support numbers of the Wulff polygon

**Theory.** Planar crystalline Wulff construction, as in `Surface.WulffPolygonMinkowski` (admissible
edge directions `dᵢ = (cos φᵢ, sin φᵢ)`, consecutive gaps including the wrap-around gap in `(0, π)`,
closed length vectors `x`, `y`, area form `Q`, mixed form `B`) and `Surface.WulffTensionShape`
(prescribed tensions `γᵢ > 0`, Wulff set `W = {p : ⟨p, nᵢ⟩ ≤ γᵢ}`).

**Results.**
* `wulff_polygon_minkowski_eq`: if `Q(y) > 0` and `Q(x) Q(y) = B(x,y)²`, then `x = λ y` for some
  real `λ` (equality case of Minkowski's mixed-area inequality; no sign condition on the lengths).
* `wulff_polygon_minimizer_unique`: a polygon with the same area and the same crystalline energy
  (measured with the support numbers of `W`) as the Wulff polygon has the same edge lengths, so it is
  a translate of `W`.
* `wulff_tension_support_attained`: the Wulff polygon of `wulff_tension_shape` has all its vertices
  in `W`, and each of its support numbers `hᵢ` is the maximum of `⟨p, nᵢ⟩` over `W`, i.e. the support
  function of `W` at `nᵢ`.

**Not covered.** Non-convex competitors (convex-hull reduction), curved convex bodies, dimension
three.

**Proof sketch.** Equality: repeat the corner-cutting induction of `wulff_polygon_minkowski`. For a
strict cut (`k = αβ sin(φₖ₊₁ − φₖ₋₁) > 0`) the identity
`Y'(B² − XY) = (B'² − X'Y') Y + k (Y' xₖ − yₖ B')²` forces `B'² = X'Y'` and `Y' xₖ = yₖ B'`; the
induction hypothesis gives `x' = λ y'`, hence `B' = λ Y'`, `xₖ = λ yₖ` and then the neighbouring
lengths. Base cases: the triangle (one-dimensional closure space) and the parallelogram
(`B² − XY = c² (x₁y₀ − x₀y₁)²`). Vertices: for vertex `vᵢ` and edge `j`, `(vᵢ − vⱼ) × dⱼ` is a sum
of `yₖ sin(φⱼ − φₖ)` over the edges from `j` to `i`, or minus the same sum over the edges from `i`
to `j`; since all angles lie in a window of length `< 2π`, one of the two sums has only
nonpositive terms.

Catalogue: SF-09 (proposed SF-09.6–SF-09.7).

Proof author: Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

/-! ### Proportional length vectors -/

private theorem xsum_prop (lam : ℝ) : ∀ T : List (ℝ × ℝ × ℝ), (∀ t ∈ T, t.2.1 = lam * t.2.2) →
    wulffPolyXSum T = lam • wulffPolyYSum T
  | [], _ => by rw [xsum_nil, ysum_nil, smul_zero]
  | t :: T, h => by
    rw [xsum_cons, ysum_cons, xsum_prop lam T (fun s hs => h s (List.mem_cons_of_mem _ hs)),
      h t (by simp), smul_add, smul_smul]

private theorem mixed_prop (lam : ℝ) : ∀ T : List (ℝ × ℝ × ℝ), (∀ t ∈ T, t.2.1 = lam * t.2.2) →
    wulffPolyMixed T = lam * wulffPolyMixed (wulffPolyDiagY T)
  | [], _ => by simp [mixed_nil, diagY_nil]
  | t :: T, h => by
    rw [diagY_cons, mixed_cons, mixed_cons, ysum_diagY,
      mixed_prop lam T (fun s hs => h s (List.mem_cons_of_mem _ hs)), h t (by simp)]
    dsimp only
    ring

private theorem mixed_diagX_prop (lam : ℝ) : ∀ T : List (ℝ × ℝ × ℝ),
    (∀ t ∈ T, t.2.1 = lam * t.2.2) →
    wulffPolyMixed (wulffPolyDiagX T) = lam ^ 2 * wulffPolyMixed (wulffPolyDiagY T)
  | [], _ => by simp [mixed_nil, diagY_nil, diagX_nil]
  | t :: T, h => by
    have hT : ∀ s ∈ T, s.2.1 = lam * s.2.2 := fun s hs => h s (List.mem_cons_of_mem _ hs)
    rw [diagX_cons, diagY_cons, mixed_cons, mixed_cons, ysum_diagX, ysum_diagY, xsum_prop lam T hT,
      mixed_diagX_prop lam T hT, h t (by simp)]
    dsimp only
    simp only [wulffPolyCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

private theorem ratio_prop (x0 y0 : ℝ) (hy0 : y0 ≠ 0) (L : List (ℝ × ℝ × ℝ))
    (h : ∀ t ∈ L, t.2.1 * y0 = x0 * t.2.2) : ∃ lam : ℝ, ∀ t ∈ L, t.2.1 = lam * t.2.2 :=
  ⟨x0 / y0, fun t ht => by rw [div_mul_eq_mul_div, eq_div_iff hy0]; exact h t ht⟩

/-! ### Strict corner cut -/

private theorem dir_between_pos {a b c : ℝ} (hab : a < b) (hbc : b < c) (hca : c - a < π) :
    ∃ α β : ℝ, cos b = α * cos a + β * cos c ∧ sin b = α * sin a + β * sin c ∧
      0 < α * β * sin (c - a) := by
  have hs : 0 < sin (c - a) := sin_pos_of_pos_of_lt_pi (by linarith) hca
  have h1 : 0 < sin (c - b) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h2 : 0 < sin (b - a) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have kc : sin (c - b) * cos a + sin (b - a) * cos c = cos b * sin (c - a) := by
    simp only [sin_sub]; ring
  have ks : sin (c - b) * sin a + sin (b - a) * sin c = sin b * sin (c - a) := by
    simp only [sin_sub]; ring
  refine ⟨sin (c - b) / sin (c - a), sin (b - a) / sin (c - a), ?_, ?_, ?_⟩
  · rw [show sin (c - b) / sin (c - a) * cos a + sin (b - a) / sin (c - a) * cos c =
        (sin (c - b) * cos a + sin (b - a) * cos c) / sin (c - a) by ring, kc,
      mul_div_assoc, div_self hs.ne', mul_one]
  · rw [show sin (c - b) / sin (c - a) * sin a + sin (b - a) / sin (c - a) * sin c =
        (sin (c - b) * sin a + sin (b - a) * sin c) / sin (c - a) by ring, ks,
      mul_div_assoc, div_self hs.ne', mul_one]
  · exact mul_pos (mul_pos (div_pos h1 hs) (div_pos h2 hs)) hs

/-- Equality survives only if the subtracted rank-one term vanishes. -/
private theorem eq_step {X Y B X' Y' B' p q k : ℝ} (hk : 0 < k)
    (hX : X + k * p * p = X') (hY : Y + k * q * q = Y') (hB : B + k * p * q = B')
    (hYpos : 0 < Y) (hIneq : 0 < Y' → X' * Y' ≤ B' ^ 2) (hEq : X * Y = B ^ 2) :
    0 < Y' ∧ X' * Y' = B' ^ 2 ∧ Y' * p = q * B' := by
  have hkq : 0 ≤ k * q * q := by rw [mul_assoc]; exact mul_nonneg hk.le (mul_self_nonneg q)
  have hY' : 0 < Y' := by linarith
  have hI := hIneq hY'
  have key : (B' ^ 2 - X' * Y') * Y + k * (Y' * p - q * B') ^ 2 = 0 := by
    have e : Y' * (B ^ 2 - X * Y) = (B' ^ 2 - X' * Y') * Y + k * (Y' * p - q * B') ^ 2 := by
      subst hX hY hB; ring
    rw [← e, hEq]; ring
  have h1 : 0 ≤ (B' ^ 2 - X' * Y') * Y := mul_nonneg (by linarith) hYpos.le
  have h2 : 0 ≤ k * (Y' * p - q * B') ^ 2 := mul_nonneg hk.le (sq_nonneg _)
  have e1 : (B' ^ 2 - X' * Y') * Y = 0 := by linarith
  have e2 : k * (Y' * p - q * B') ^ 2 = 0 := by linarith
  refine ⟨hY', ?_, ?_⟩
  · have := (mul_eq_zero.mp e1).resolve_right hYpos.ne'
    linarith
  · have h3 : (Y' * p - q * B') ^ 2 = 0 := (mul_eq_zero.mp e2).resolve_left hk.ne'
    nlinarith [sq_nonneg (Y' * p - q * B')]

private theorem cut_eq (T T' pre post : List (ℝ × ℝ × ℝ)) (a b c xa ya xb yb xc yc α β : ℝ)
    (hT : T = pre ++ (a, xa, ya) :: (b, xb, yb) :: (c, xc, yc) :: post)
    (hT' : T' = pre ++ (a, xa + α * xb, ya + α * yb) :: (c, xc + β * xb, yc + β * yb) :: post)
    (hcos : cos b = α * cos a + β * cos c) (hsin : sin b = α * sin a + β * sin c)
    (hk : 0 < α * β * sin (c - a))
    (hA' : WulffPolyAngles (T'.map Prod.fst)) (hX' : wulffPolyXSum T' = 0)
    (hY' : wulffPolyYSum T' = 0)
    (hpos : 0 < wulffPolyMixed (wulffPolyDiagY T))
    (hEq : wulffPolyMixed (wulffPolyDiagX T) * wulffPolyMixed (wulffPolyDiagY T) =
      wulffPolyMixed T ^ 2)
    (hIH : WulffPolyAngles (T'.map Prod.fst) → wulffPolyXSum T' = 0 → wulffPolyYSum T' = 0 →
      0 < wulffPolyMixed (wulffPolyDiagY T') →
      wulffPolyMixed (wulffPolyDiagX T') * wulffPolyMixed (wulffPolyDiagY T') =
        wulffPolyMixed T' ^ 2 →
      ∃ lam : ℝ, ∀ t ∈ T', t.2.1 = lam * t.2.2) :
    ∃ lam : ℝ, ∀ t ∈ T, t.2.1 = lam * t.2.2 := by
  have hB := mixed_cut pre post a b c xa ya xb yb xc yc α β hcos hsin
  have hX := mixed_cut (wulffPolyDiagX pre) (wulffPolyDiagX post) a b c xa xa xb xb xc xc α β
    hcos hsin
  have hY := mixed_cut (wulffPolyDiagY pre) (wulffPolyDiagY post) a b c ya ya yb yb yc yc α β
    hcos hsin
  have eX : wulffPolyDiagX T = wulffPolyDiagX pre ++ (a, xa, xa) :: (b, xb, xb) :: (c, xc, xc) ::
      wulffPolyDiagX post := by rw [hT]; simp [wulffPolyDiagX]
  have eY : wulffPolyDiagY T = wulffPolyDiagY pre ++ (a, ya, ya) :: (b, yb, yb) :: (c, yc, yc) ::
      wulffPolyDiagY post := by rw [hT]; simp [wulffPolyDiagY]
  have eX' : wulffPolyDiagX T' = wulffPolyDiagX pre ++ (a, xa + α * xb, xa + α * xb) ::
      (c, xc + β * xb, xc + β * xb) :: wulffPolyDiagX post := by rw [hT']; simp [wulffPolyDiagX]
  have eY' : wulffPolyDiagY T' = wulffPolyDiagY pre ++ (a, ya + α * yb, ya + α * yb) ::
      (c, yc + β * yb, yc + β * yb) :: wulffPolyDiagY post := by rw [hT']; simp [wulffPolyDiagY]
  rw [← hT, ← hT'] at hB
  rw [← eX, ← eX'] at hX
  rw [← eY, ← eY'] at hY
  obtain ⟨hYpos', hEq', hrel⟩ := eq_step hk hX hY hB hpos
    (fun h => wulff_polygon_minkowski T' hA' hX' hY' h) hEq
  obtain ⟨lam, hlam⟩ := hIH hA' hX' hY' hYpos' hEq'
  have hB' := mixed_prop lam T' hlam
  have hb : xb = lam * yb := by
    rw [hB'] at hrel
    have : wulffPolyMixed (wulffPolyDiagY T') * (xb - lam * yb) = 0 := by linear_combination hrel
    linarith [(mul_eq_zero.mp this).resolve_left hYpos'.ne']
  have ha := hlam (a, xa + α * xb, ya + α * yb) (by rw [hT']; simp)
  have hc := hlam (c, xc + β * xb, yc + β * yb) (by rw [hT']; simp)
  dsimp only at ha hc
  refine ⟨lam, fun t ht => ?_⟩
  rw [hT] at ht
  simp only [List.mem_append, List.mem_cons] at ht
  rcases ht with ht | rfl | rfl | rfl | ht
  · exact hlam t (by rw [hT']; simp [ht])
  · dsimp only; rw [hb] at ha; linear_combination ha
  · exact hb
  · dsimp only; rw [hb] at hc; linear_combination hc
  · exact hlam t (by rw [hT']; simp [ht])

/-! ### Base cases -/

private theorem three_eq_alg {p0 q0 p1 q1 p2 q2 x0 x1 x2 y0 y1 y2 Fy : ℝ}
    (h12 : p1 * q2 - q1 * p2 ≠ 0)
    (hx1 : x0 * p0 + x1 * p1 + x2 * p2 = 0) (hx2 : x0 * q0 + x1 * q1 + x2 * q2 = 0)
    (hy1 : y0 * p0 + y1 * p1 + y2 * p2 = 0) (hy2 : y0 * q0 + y1 * q1 + y2 * q2 = 0)
    (hFy : Fy = y0 * y1 * (p0 * q1 - q0 * p1) + y0 * y2 * (p0 * q2 - q0 * p2) +
      y1 * y2 * (p1 * q2 - q1 * p2))
    (hpos : 0 < Fy) :
    y0 ≠ 0 ∧ x1 * y0 = x0 * y1 ∧ x2 * y0 = x0 * y2 := by
  have R1x : x0 * (p0 * q2 - q0 * p2) + x1 * (p1 * q2 - q1 * p2) = 0 := by
    linear_combination q2 * hx1 - p2 * hx2
  have R1y : y0 * (p0 * q2 - q0 * p2) + y1 * (p1 * q2 - q1 * p2) = 0 := by
    linear_combination q2 * hy1 - p2 * hy2
  have R2x : x0 * (p0 * q1 - q0 * p1) - x2 * (p1 * q2 - q1 * p2) = 0 := by
    linear_combination q1 * hx1 - p1 * hx2
  have R2y : y0 * (p0 * q1 - q0 * p1) - y2 * (p1 * q2 - q1 * p2) = 0 := by
    linear_combination q1 * hy1 - p1 * hy2
  have eFy : (p1 * q2 - q1 * p2) * Fy =
      -((p0 * q1 - q0 * p1) * (p0 * q2 - q0 * p2)) * y0 * y0 := by
    rw [hFy]
    linear_combination y0 * (p0 * q1 - q0 * p1) * R1y + y2 * (p1 * q2 - q1 * p2) * R1y
  refine ⟨fun hy0 => ?_, ?_, ?_⟩
  · have h0 : (p1 * q2 - q1 * p2) * Fy = 0 := by rw [eFy, hy0]; ring
    linarith [(mul_eq_zero.mp h0).resolve_left h12]
  · have h0 : (p1 * q2 - q1 * p2) * (x1 * y0 - x0 * y1) = 0 := by
      linear_combination y0 * R1x - x0 * R1y
    linarith [(mul_eq_zero.mp h0).resolve_left h12]
  · have h0 : (p1 * q2 - q1 * p2) * (x2 * y0 - x0 * y2) = 0 := by
      linear_combination -y0 * R2x + x0 * R2y
    linarith [(mul_eq_zero.mp h0).resolve_left h12]

private theorem three_eq (a0 a1 a2 x0 y0 x1 y1 x2 y2 : ℝ) (h12 : sin (a2 - a1) ≠ 0)
    (hX : wulffPolyXSum [(a0, x0, y0), (a1, x1, y1), (a2, x2, y2)] = 0)
    (hY : wulffPolyYSum [(a0, x0, y0), (a1, x1, y1), (a2, x2, y2)] = 0)
    (hW : 0 < wulffPolyMixed (wulffPolyDiagY [(a0, x0, y0), (a1, x1, y1), (a2, x2, y2)])) :
    ∃ lam : ℝ, ∀ t ∈ [(a0, x0, y0), (a1, x1, y1), (a2, x2, y2)], t.2.1 = lam * t.2.2 := by
  have hx1 := congrArg Prod.fst hX
  have hx2 := congrArg Prod.snd hX
  have hy1 := congrArg Prod.fst hY
  have hy2 := congrArg Prod.snd hY
  simp only [xsum_cons, ysum_cons, xsum_nil, ysum_nil, wulffPolyDir, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at hx1 hx2 hy1 hy2
  rw [sin_sub] at h12
  obtain ⟨hy0, r1, r2⟩ := three_eq_alg (p0 := cos a0) (q0 := sin a0) (p1 := cos a1)
    (q1 := sin a1) (p2 := cos a2) (q2 := sin a2) (x0 := x0) (x1 := x1) (x2 := x2) (y0 := y0)
    (y1 := y1) (y2 := y2) (fun h => h12 (by linear_combination h)) (by linear_combination hx1)
    (by linear_combination hx2) (by linear_combination hy1) (by linear_combination hy2)
    (by
      simp only [diagY_cons, diagY_nil, mixed_cons, mixed_nil, ysum_cons, ysum_nil,
        wulffPolyCross, wulffPolyDir, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, Prod.fst_zero, Prod.snd_zero]
      ring) hW
  refine ratio_prop x0 y0 hy0 _ fun t ht => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · rfl
  · exact r1
  · exact r2

private theorem four_eq_alg {p0 q0 p1 q1 x0 x1 x2 x3 y0 y1 y2 y3 Fx Fy F : ℝ}
    (hc : p0 * q1 - q0 * p1 ≠ 0)
    (hx1 : x0 * p0 + x1 * p1 - x2 * p0 - x3 * p1 = 0)
    (hx2 : x0 * q0 + x1 * q1 - x2 * q0 - x3 * q1 = 0)
    (hy1 : y0 * p0 + y1 * p1 - y2 * p0 - y3 * p1 = 0)
    (hy2 : y0 * q0 + y1 * q1 - y2 * q0 - y3 * q1 = 0)
    (hFx : Fx = (p0 * q1 - q0 * p1) * (x0 * x1 - x0 * x3 + x1 * x2 + x2 * x3))
    (hFy : Fy = (p0 * q1 - q0 * p1) * (y0 * y1 - y0 * y3 + y1 * y2 + y2 * y3))
    (hF : F = (p0 * q1 - q0 * p1) * (x0 * y1 - x0 * y3 + x1 * y2 + x2 * y3))
    (hpos : 0 < Fy) (hEq : Fx * Fy = F ^ 2) :
    y0 ≠ 0 ∧ x1 * y0 = x0 * y1 ∧ x2 * y0 = x0 * y2 ∧ x3 * y0 = x0 * y3 := by
  set c := p0 * q1 - q0 * p1
  have e02 : (x0 - x2) * c = 0 := by linear_combination q1 * hx1 - p1 * hx2
  have e13 : (x1 - x3) * c = 0 := by linear_combination p0 * hx2 - q0 * hx1
  have f02 : (y0 - y2) * c = 0 := by linear_combination q1 * hy1 - p1 * hy2
  have f13 : (y1 - y3) * c = 0 := by linear_combination p0 * hy2 - q0 * hy1
  have hx2' : x2 = x0 := by linarith [(mul_eq_zero.mp e02).resolve_right hc]
  have hx3' : x3 = x1 := by linarith [(mul_eq_zero.mp e13).resolve_right hc]
  have hy2' : y2 = y0 := by linarith [(mul_eq_zero.mp f02).resolve_right hc]
  have hy3' : y3 = y1 := by linarith [(mul_eq_zero.mp f13).resolve_right hc]
  subst x2 x3 y2 y3
  rw [hFy] at hpos
  rw [hFx, hFy, hF] at hEq
  have hy0 : y0 ≠ 0 := by rintro rfl; simp at hpos
  have hsq : (c * (x1 * y0 - x0 * y1)) ^ 2 = 0 := by linear_combination -hEq
  have h0 : c * (x1 * y0 - x0 * y1) = 0 := by nlinarith [sq_nonneg (c * (x1 * y0 - x0 * y1))]
  have hr : x1 * y0 = x0 * y1 := by linarith [(mul_eq_zero.mp h0).resolve_left hc]
  exact ⟨hy0, hr, by ring, hr⟩

private theorem para_eq (a0 a1 x0 y0 x1 y1 x2 y2 x3 y3 : ℝ) (hc : sin (a1 - a0) ≠ 0)
    (hX : wulffPolyXSum [(a0, x0, y0), (a1, x1, y1), (a0 + π, x2, y2), (a1 + π, x3, y3)] = 0)
    (hY : wulffPolyYSum [(a0, x0, y0), (a1, x1, y1), (a0 + π, x2, y2), (a1 + π, x3, y3)] = 0)
    (hW : 0 < wulffPolyMixed (wulffPolyDiagY
      [(a0, x0, y0), (a1, x1, y1), (a0 + π, x2, y2), (a1 + π, x3, y3)]))
    (hEq : wulffPolyMixed (wulffPolyDiagX
        [(a0, x0, y0), (a1, x1, y1), (a0 + π, x2, y2), (a1 + π, x3, y3)]) *
        wulffPolyMixed (wulffPolyDiagY
          [(a0, x0, y0), (a1, x1, y1), (a0 + π, x2, y2), (a1 + π, x3, y3)]) =
      wulffPolyMixed [(a0, x0, y0), (a1, x1, y1), (a0 + π, x2, y2), (a1 + π, x3, y3)] ^ 2) :
    ∃ lam : ℝ, ∀ t ∈ [(a0, x0, y0), (a1, x1, y1), (a0 + π, x2, y2), (a1 + π, x3, y3)],
      t.2.1 = lam * t.2.2 := by
  have hx1 := congrArg Prod.fst hX
  have hx2 := congrArg Prod.snd hX
  have hy1 := congrArg Prod.fst hY
  have hy2 := congrArg Prod.snd hY
  simp only [xsum_cons, ysum_cons, xsum_nil, ysum_nil, wulffPolyDir, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero, cos_add_pi,
    sin_add_pi] at hx1 hx2 hy1 hy2
  rw [sin_sub] at hc
  obtain ⟨hy0, r1, r2, r3⟩ := four_eq_alg (p0 := cos a0) (q0 := sin a0) (p1 := cos a1)
    (q1 := sin a1) (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (y0 := y0) (y1 := y1) (y2 := y2)
    (y3 := y3) (fun h => hc (by linear_combination h)) (by linear_combination hx1)
    (by linear_combination hx2) (by linear_combination hy1) (by linear_combination hy2)
    (by
      simp only [diagX_cons, diagX_nil, mixed_cons, mixed_nil, ysum_cons, ysum_nil,
        wulffPolyCross, wulffPolyDir, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, Prod.fst_zero, Prod.snd_zero, cos_add_pi, sin_add_pi]
      ring)
    (by
      simp only [diagY_cons, diagY_nil, mixed_cons, mixed_nil, ysum_cons, ysum_nil,
        wulffPolyCross, wulffPolyDir, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, Prod.fst_zero, Prod.snd_zero, cos_add_pi, sin_add_pi]
      ring)
    (by
      simp only [mixed_cons, mixed_nil, ysum_cons, ysum_nil,
        wulffPolyCross, wulffPolyDir, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, Prod.fst_zero, Prod.snd_zero, cos_add_pi, sin_add_pi]
      ring) hW hEq
  refine ratio_prop x0 y0 hy0 _ fun t ht => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · rfl
  · exact r1
  · exact r2
  · exact r3

/-! ### Cyclic relabelling of proportionality -/

private theorem prop_rot_fwd (lam φ φ' x y : ℝ) (S : List (ℝ × ℝ × ℝ))
    (h : ∀ t ∈ S ++ [(φ', x, y)], t.2.1 = lam * t.2.2) :
    ∀ t ∈ (φ, x, y) :: S, t.2.1 = lam * t.2.2 := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact h (φ', x, y) (by simp)
  · exact h t (by simp [ht])

private theorem prop_rot_bwd (lam φ φ' x y : ℝ) (S : List (ℝ × ℝ × ℝ))
    (h : ∀ t ∈ (φ, x, y) :: S, t.2.1 = lam * t.2.2) :
    ∀ t ∈ S ++ [(φ', x, y)], t.2.1 = lam * t.2.2 := by
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · exact h t (List.mem_cons_of_mem _ ht)
  · rw [List.mem_singleton] at ht
    subst ht
    exact h (φ, x, y) (by simp)

/-! ### The equality case -/

private theorem eq_aux : ∀ (n : ℕ) (T : List (ℝ × ℝ × ℝ)), T.length ≤ n →
    WulffPolyAngles (T.map Prod.fst) → wulffPolyXSum T = 0 → wulffPolyYSum T = 0 →
    0 < wulffPolyMixed (wulffPolyDiagY T) →
    wulffPolyMixed (wulffPolyDiagX T) * wulffPolyMixed (wulffPolyDiagY T) =
      wulffPolyMixed T ^ 2 →
    ∃ lam : ℝ, ∀ t ∈ T, t.2.1 = lam * t.2.2 := by
  intro n
  induction n with
  | zero =>
    intro T hlen hA _ _ _ _
    rcases T with _ | ⟨t, T⟩
    · exact absurd hA (by simp [WulffPolyAngles])
    · simp at hlen
  | succ n ih =>
    intro T hlen hA hX hY hW hEq
    rcases T with _ | ⟨⟨a0, x0, y0⟩, _ | ⟨⟨a1, x1, y1⟩, _ | ⟨⟨a2, x2, y2⟩, _ | ⟨⟨a3, x3, y3⟩,
      _ | ⟨⟨a4, x4, y4⟩, rest⟩⟩⟩⟩⟩
    · exact absurd hA (by simp [WulffPolyAngles])
    · simp only [List.map_cons, List.map_nil, WulffPolyAngles, wulffPolyLast] at hA
      linarith [hA.2.1, pi_pos]
    · simp only [List.map_cons, List.map_nil, WulffPolyAngles, WulffPolyGaps, wulffPolyLast] at hA
      linarith [hA.1.1.2, hA.2.1]
    · simp only [List.map_cons, List.map_nil, WulffPolyAngles, WulffPolyGaps, wulffPolyLast] at hA
      obtain ⟨⟨⟨-, -⟩, ⟨h12, g12⟩, -⟩, -, -⟩ := hA
      exact three_eq a0 a1 a2 x0 y0 x1 y1 x2 y2
        (sin_pos_of_pos_of_lt_pi (by linarith) g12).ne' hX hY hW
    · simp only [List.map_cons, List.map_nil, WulffPolyAngles, WulffPolyGaps, wulffPolyLast] at hA
      obtain ⟨⟨⟨h01, g01⟩, ⟨h12, g12⟩, ⟨h23, g23⟩, -⟩, s1, s2⟩ := hA
      have hn : 3 ≤ n := by simp only [List.length_cons, List.length_nil] at hlen; omega
      by_cases c1 : a2 - a0 < π
      · obtain ⟨α, β, hcos, hsin, hk⟩ := dir_between_pos (by linarith : a0 < a1) h12 c1
        exact cut_eq _ _ [] [(a3, x3, y3)] a0 a1 a2 x0 y0 x1 y1 x2 y2 α β rfl rfl hcos hsin hk
          (by
            simp only [List.nil_append, List.map_cons, List.map_nil, WulffPolyAngles,
              WulffPolyGaps, wulffPolyLast]
            exact ⟨⟨⟨by linarith, c1⟩, ⟨h23, g23⟩, trivial⟩, s1, s2⟩)
          ((xsum_cut [] _ a0 a1 a2 x0 y0 x1 y1 x2 y2 α β hcos hsin).symm.trans hX)
          ((ysum_cut [] _ a0 a1 a2 x0 y0 x1 y1 x2 y2 α β hcos hsin).symm.trans hY) hW hEq
          (ih _ (by simp only [List.length_cons, List.length_nil, List.nil_append]; omega))
      by_cases c2 : a3 - a1 < π
      · obtain ⟨α, β, hcos, hsin, hk⟩ := dir_between_pos h12 h23 c2
        exact cut_eq _ _ [(a0, x0, y0)] [] a1 a2 a3 x1 y1 x2 y2 x3 y3 α β rfl rfl hcos hsin hk
          (by
            simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
              WulffPolyAngles, WulffPolyGaps, wulffPolyLast]
            exact ⟨⟨⟨h01, g01⟩, ⟨by linarith, c2⟩, trivial⟩, s1, s2⟩)
          ((xsum_cut [(a0, x0, y0)] [] a1 a2 a3 x1 y1 x2 y2 x3 y3 α β hcos hsin).symm.trans hX)
          ((ysum_cut [(a0, x0, y0)] [] a1 a2 a3 x1 y1 x2 y2 x3 y3 α β hcos hsin).symm.trans hY)
          hW hEq
          (ih _ (by
            simp only [List.length_cons, List.length_nil, List.nil_append, List.cons_append]
            omega))
      by_cases c3 : π < a2 - a0
      · -- relabel cyclically: move the first edge to the end
        set S : List (ℝ × ℝ × ℝ) := [(a1, x1, y1), (a2, x2, y2), (a3, x3, y3)] with hS
        have rX : wulffPolyXSum (S ++ [(a0 + 2 * π, x0, y0)]) = 0 :=
          (xsum_rotate a0 _ x0 y0 S rfl).trans hX
        have rY : wulffPolyYSum (S ++ [(a0 + 2 * π, x0, y0)]) = 0 :=
          (ysum_rotate a0 _ x0 y0 S rfl).trans hY
        have rF : wulffPolyMixed (S ++ [(a0 + 2 * π, x0, y0)]) =
            wulffPolyMixed ((a0, x0, y0) :: S) := mixed_rotate a0 _ x0 y0 S rfl hX hY
        have rFx : wulffPolyMixed (wulffPolyDiagX (S ++ [(a0 + 2 * π, x0, y0)])) =
            wulffPolyMixed (wulffPolyDiagX ((a0, x0, y0) :: S)) :=
          mixed_rotate a0 _ x0 x0 (wulffPolyDiagX S) rfl
            ((xsum_diagX ((a0, x0, y0) :: S)).trans hX) ((ysum_diagX ((a0, x0, y0) :: S)).trans hX)
        have rFy : wulffPolyMixed (wulffPolyDiagY (S ++ [(a0 + 2 * π, x0, y0)])) =
            wulffPolyMixed (wulffPolyDiagY ((a0, x0, y0) :: S)) :=
          mixed_rotate a0 _ y0 y0 (wulffPolyDiagY S) rfl
            ((xsum_diagY ((a0, x0, y0) :: S)).trans hY) ((ysum_diagY ((a0, x0, y0) :: S)).trans hY)
        have hW' : 0 < wulffPolyMixed (wulffPolyDiagY (S ++ [(a0 + 2 * π, x0, y0)])) :=
          lt_of_lt_of_eq hW rFy.symm
        have hEq' : wulffPolyMixed (wulffPolyDiagX (S ++ [(a0 + 2 * π, x0, y0)])) *
            wulffPolyMixed (wulffPolyDiagY (S ++ [(a0 + 2 * π, x0, y0)])) =
            wulffPolyMixed (S ++ [(a0 + 2 * π, x0, y0)]) ^ 2 := by rw [rFx, rFy, rF]; exact hEq
        obtain ⟨α, β, hcos, hsin, hk⟩ :=
          dir_between_pos h23 (by linarith : a3 < a0 + 2 * π) (by linarith : a0 + 2 * π - a2 < π)
        obtain ⟨lam, hlam⟩ := cut_eq _ _ [(a1, x1, y1)] [] a2 a3 (a0 + 2 * π) x2 y2 x3 y3 x0 y0
          α β rfl rfl hcos hsin hk
          (by
            simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
              WulffPolyAngles, WulffPolyGaps, wulffPolyLast]
            exact ⟨⟨⟨h12, g12⟩, ⟨by linarith, by linarith⟩, trivial⟩, by linarith, by linarith⟩)
          ((xsum_cut [(a1, x1, y1)] [] a2 a3 (a0 + 2 * π) x2 y2 x3 y3 x0 y0 α β hcos
            hsin).symm.trans rX)
          ((ysum_cut [(a1, x1, y1)] [] a2 a3 (a0 + 2 * π) x2 y2 x3 y3 x0 y0 α β hcos
            hsin).symm.trans rY) hW' hEq'
          (ih _ (by
            simp only [List.length_cons, List.length_nil, List.nil_append, List.cons_append]
            omega))
        exact ⟨lam, prop_rot_fwd lam a0 (a0 + 2 * π) x0 y0 S hlam⟩
      by_cases c4 : π < a3 - a1
      · -- relabel cyclically: move the last edge to the front
        set S : List (ℝ × ℝ × ℝ) := [(a0, x0, y0), (a1, x1, y1), (a2, x2, y2)] with hS
        have hφ : a3 = a3 - 2 * π + 2 * π := by ring
        have rX : wulffPolyXSum ((a3 - 2 * π, x3, y3) :: S) = 0 :=
          (xsum_rotate (a3 - 2 * π) a3 x3 y3 S hφ).symm.trans hX
        have rY : wulffPolyYSum ((a3 - 2 * π, x3, y3) :: S) = 0 :=
          (ysum_rotate (a3 - 2 * π) a3 x3 y3 S hφ).symm.trans hY
        have rF : wulffPolyMixed (S ++ [(a3, x3, y3)]) =
            wulffPolyMixed ((a3 - 2 * π, x3, y3) :: S) :=
          mixed_rotate (a3 - 2 * π) a3 x3 y3 S hφ rX rY
        have rFx : wulffPolyMixed (wulffPolyDiagX (S ++ [(a3, x3, y3)])) =
            wulffPolyMixed (wulffPolyDiagX ((a3 - 2 * π, x3, y3) :: S)) :=
          mixed_rotate (a3 - 2 * π) a3 x3 x3 (wulffPolyDiagX S) hφ
            ((xsum_diagX ((a3 - 2 * π, x3, y3) :: S)).trans rX)
            ((ysum_diagX ((a3 - 2 * π, x3, y3) :: S)).trans rX)
        have rFy : wulffPolyMixed (wulffPolyDiagY (S ++ [(a3, x3, y3)])) =
            wulffPolyMixed (wulffPolyDiagY ((a3 - 2 * π, x3, y3) :: S)) :=
          mixed_rotate (a3 - 2 * π) a3 y3 y3 (wulffPolyDiagY S) hφ
            ((xsum_diagY ((a3 - 2 * π, x3, y3) :: S)).trans rY)
            ((ysum_diagY ((a3 - 2 * π, x3, y3) :: S)).trans rY)
        have hW' : 0 < wulffPolyMixed (wulffPolyDiagY ((a3 - 2 * π, x3, y3) :: S)) :=
          lt_of_lt_of_eq hW rFy
        have hEq' : wulffPolyMixed (wulffPolyDiagX ((a3 - 2 * π, x3, y3) :: S)) *
            wulffPolyMixed (wulffPolyDiagY ((a3 - 2 * π, x3, y3) :: S)) =
            wulffPolyMixed ((a3 - 2 * π, x3, y3) :: S) ^ 2 := by
          rw [← rFx, ← rFy, ← rF]; exact hEq
        obtain ⟨α, β, hcos, hsin, hk⟩ :=
          dir_between_pos (by linarith : a3 - 2 * π < a0) h01 (by linarith : a1 - (a3 - 2 * π) < π)
        obtain ⟨lam, hlam⟩ := cut_eq _ _ [] [(a2, x2, y2)] (a3 - 2 * π) a0 a1 x3 y3 x0 y0 x1 y1
          α β rfl rfl hcos hsin hk
          (by
            simp only [List.nil_append, List.map_cons, List.map_nil,
              WulffPolyAngles, WulffPolyGaps, wulffPolyLast]
            exact ⟨⟨⟨by linarith, by linarith⟩, ⟨h12, g12⟩, trivial⟩, by linarith, by linarith⟩)
          ((xsum_cut [] [(a2, x2, y2)] (a3 - 2 * π) a0 a1 x3 y3 x0 y0 x1 y1 α β hcos
            hsin).symm.trans rX)
          ((ysum_cut [] [(a2, x2, y2)] (a3 - 2 * π) a0 a1 x3 y3 x0 y0 x1 y1 α β hcos
            hsin).symm.trans rY) hW' hEq'
          (ih _ (by simp only [List.length_cons, List.length_nil, List.nil_append]; omega))
        exact ⟨lam, prop_rot_bwd lam (a3 - 2 * π) a3 x3 y3 S hlam⟩
      -- the remaining configuration is a parallelogram
      have e2 : a2 = a0 + π := by linarith
      have e3 : a3 = a1 + π := by linarith
      subst e2 e3
      exact para_eq a0 a1 x0 y0 x1 y1 x2 y2 x3 y3
        (sin_pos_of_pos_of_lt_pi (by linarith) g01).ne' hX hY hW hEq
    · simp only [List.map_cons, WulffPolyAngles, WulffPolyGaps, wulffPolyLast] at hA
      obtain ⟨⟨⟨h01, g01⟩, ⟨h12, g12⟩, ⟨h23, g23⟩, ⟨h34, g34⟩, hrest⟩, s1, s2⟩ := hA
      have hlast := gaps_le_last (rest.map Prod.fst) a4 hrest
      by_cases c1 : a2 - a0 < π
      · obtain ⟨α, β, hcos, hsin, hk⟩ := dir_between_pos (by linarith : a0 < a1) h12 c1
        exact cut_eq _ _ [] ((a3, x3, y3) :: (a4, x4, y4) :: rest) a0 a1 a2 x0 y0 x1 y1 x2 y2
          α β rfl rfl hcos hsin hk
          (by
            simp only [List.nil_append, List.map_cons, WulffPolyAngles, WulffPolyGaps,
              wulffPolyLast]
            exact ⟨⟨⟨by linarith, c1⟩, ⟨h23, g23⟩, ⟨h34, g34⟩, hrest⟩, s1, s2⟩)
          ((xsum_cut [] _ a0 a1 a2 x0 y0 x1 y1 x2 y2 α β hcos hsin).symm.trans hX)
          ((ysum_cut [] _ a0 a1 a2 x0 y0 x1 y1 x2 y2 α β hcos hsin).symm.trans hY) hW hEq
          (ih _ (by simp only [List.length_cons, List.nil_append] at hlen ⊢; omega))
      by_cases c3 : a4 - a2 < π
      · obtain ⟨α, β, hcos, hsin, hk⟩ := dir_between_pos h23 h34 c3
        exact cut_eq _ _ [(a0, x0, y0), (a1, x1, y1)] rest a2 a3 a4 x2 y2 x3 y3 x4 y4
          α β rfl rfl hcos hsin hk
          (by
            simp only [List.cons_append, List.nil_append, List.map_cons, WulffPolyAngles,
              WulffPolyGaps, wulffPolyLast]
            exact ⟨⟨⟨h01, g01⟩, ⟨h12, g12⟩, ⟨by linarith, c3⟩, hrest⟩, s1, s2⟩)
          ((xsum_cut [(a0, x0, y0), (a1, x1, y1)] rest a2 a3 a4 x2 y2 x3 y3 x4 y4 α β hcos
            hsin).symm.trans hX)
          ((ysum_cut [(a0, x0, y0), (a1, x1, y1)] rest a2 a3 a4 x2 y2 x3 y3 x4 y4 α β hcos
            hsin).symm.trans hY) hW hEq
          (ih _ (by
            simp only [List.length_cons, List.nil_append, List.cons_append] at hlen ⊢
            omega))
      exfalso
      linarith

/-- **Equality in Minkowski's mixed-area inequality for polygons.** For closed length vectors `x`,
`y` on admissible directions with `Q(y) > 0`, equality `Q(x) Q(y) = B(x,y)²` forces `x = λ y`. No
sign condition on the lengths is needed. -/
theorem wulff_polygon_minkowski_eq (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hX : wulffPolyXSum T = 0)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyMixed (wulffPolyDiagY T))
    (hEq : wulffPolyMixed (wulffPolyDiagX T) * wulffPolyMixed (wulffPolyDiagY T) =
      wulffPolyMixed T ^ 2) :
    ∃ lam : ℝ, ∀ t ∈ T, t.2.1 = lam * t.2.2 :=
  eq_aux T.length T le_rfl hA hX hY hW hEq

/-- **Uniqueness of the Wulff polygon.** A closed polygon with the same edge directions, the same
area and the same crystalline energy (with the support numbers of `W`) as the Wulff polygon `W` has
the same edge lengths as `W`, so it is a translate of `W`. -/
theorem wulff_polygon_minimizer_unique (v v' w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hX : wulffPolyXSum T = 0)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace v' (wulffPolyEdgesY T))
    (hArea : wulffPolyShoelace v (wulffPolyEdgesX T) = wulffPolyShoelace v' (wulffPolyEdgesY T))
    (hE : wulffPolyEnergy w T = wulffPolyEnergy w (wulffPolyDiagY T)) :
    ∀ t ∈ T, t.2.1 = t.2.2 := by
  have hYd : wulffPolyXSum (wulffPolyDiagY T) = 0 := (xsum_diagY T).trans hY
  have hWY : wulffPolyShoelace v' (wulffPolyEdgesY T) = wulffPolyMixed (wulffPolyDiagY T) := by
    rw [edgesY_eq, wulffPolyShoelace_eq_mixed v' _ hYd, diagX_diagY]
  have hEW : wulffPolyEnergy w (wulffPolyDiagY T) = wulffPolyMixed (wulffPolyDiagY T) := by
    rw [energy_eq, hYd, swap_diagY]
    simp [wulffPolyCross]
  rw [wulffPolyShoelace_eq_mixed v T hX, hWY] at hArea
  rw [wulffPolyEnergy_eq_mixed w T hX hY, hEW] at hE
  rw [hWY] at hW
  obtain ⟨lam, hlam⟩ := wulff_polygon_minkowski_eq T hA hX hY hW (by rw [hArea, hE]; ring)
  have hB := mixed_prop lam T hlam
  have hl : lam = 1 := by
    rw [hE] at hB
    have : wulffPolyMixed (wulffPolyDiagY T) * (lam - 1) = 0 := by linear_combination -hB
    linarith [(mul_eq_zero.mp this).resolve_left hW.ne']
  intro t ht
  rw [hlam t ht, hl, one_mul]

/-! ### Vertices of a convex closed walk -/

private theorem cross_add_left (u v d : ℝ × ℝ) :
    wulffPolyCross (u + v) d = wulffPolyCross u d + wulffPolyCross v d := by
  simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add]; ring

private theorem cross_ysum_cons (k : ℝ × ℝ × ℝ) (L : List (ℝ × ℝ × ℝ)) (a : ℝ) :
    wulffPolyCross (wulffPolyYSum (k :: L)) (wulffPolyDir a) =
      k.2.2 * sin (a - k.1) + wulffPolyCross (wulffPolyYSum L) (wulffPolyDir a) := by
  rw [ysum_cons]
  simp only [wulffPolyCross, wulffPolyDir, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, sin_sub]
  ring

private theorem cross_ysum_append (A B : List (ℝ × ℝ × ℝ)) (d : ℝ × ℝ) :
    wulffPolyCross (wulffPolyYSum (A ++ B)) d =
      wulffPolyCross (wulffPolyYSum A) d + wulffPolyCross (wulffPolyYSum B) d := by
  rw [ysum_append, cross_add_left]

private theorem cross_ysum_nonneg (a : ℝ) : ∀ L : List (ℝ × ℝ × ℝ),
    (∀ k ∈ L, 0 ≤ k.2.2 * sin (a - k.1)) → 0 ≤ wulffPolyCross (wulffPolyYSum L) (wulffPolyDir a)
  | [], _ => by simp [ysum_nil, wulffPolyCross]
  | k :: L, h => by
    rw [cross_ysum_cons]
    exact add_nonneg (h k (by simp))
      (cross_ysum_nonneg a L (fun j hj => h j (List.mem_cons_of_mem _ hj)))

private theorem cross_ysum_nonpos (a : ℝ) : ∀ L : List (ℝ × ℝ × ℝ),
    (∀ k ∈ L, k.2.2 * sin (a - k.1) ≤ 0) → wulffPolyCross (wulffPolyYSum L) (wulffPolyDir a) ≤ 0
  | [], _ => by simp [ysum_nil, wulffPolyCross]
  | k :: L, h => by
    rw [cross_ysum_cons]
    exact add_nonpos (h k (by simp))
      (cross_ysum_nonpos a L (fun j hj => h j (List.mem_cons_of_mem _ hj)))

private theorem sin_nonneg_lo {x : ℝ} (h1 : -(2 * π) ≤ x) (h2 : x ≤ -π) : 0 ≤ sin x := by
  have := sin_nonneg_of_nonneg_of_le_pi (x := x + 2 * π) (by linarith) (by linarith)
  rwa [sin_add_two_pi] at this

private theorem sin_nonpos_mid {x : ℝ} (h1 : -π ≤ x) (h2 : x ≤ 0) : sin x ≤ 0 := by
  have := sin_nonneg_of_nonneg_of_le_pi (x := -x) (by linarith) (by linarith)
  rw [sin_neg] at this
  linarith

private theorem sin_nonpos_hi {x : ℝ} (h1 : π ≤ x) (h2 : x ≤ 2 * π) : sin x ≤ 0 := by
  have := sin_nonneg_of_nonneg_of_le_pi (x := x - π) (by linarith) (by linarith)
  rw [sin_sub_pi] at this
  linarith

private theorem gaps_tail_eq (x : ℝ) (L : List ℝ) (h : WulffPolyGaps (x :: L)) : WulffPolyGaps L := by
  rcases L with _ | ⟨y, L⟩
  · trivial
  · exact h.2

private theorem gaps_head_lt : ∀ (x : ℝ) (L : List ℝ), WulffPolyGaps (x :: L) → ∀ y ∈ L, x < y
  | _, [], _, y, hy => absurd hy (by simp)
  | x, b :: L, h, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1.1
    · exact lt_trans h.1.1 (gaps_head_lt b L h.2 y hy)

private theorem gaps_mem_le_last : ∀ (x : ℝ) (L : List ℝ), WulffPolyGaps (x :: L) →
    ∀ y ∈ x :: L, y ≤ wulffPolyLast x L
  | x, [], _, y, hy => by rw [List.mem_singleton] at hy; rw [hy]; rfl
  | x, b :: L, h, y, hy => by
    have ih := gaps_mem_le_last b L h.2
    rcases List.mem_cons.mp hy with rfl | hy
    · exact le_trans h.1.1.le (ih b (by simp))
    · exact ih y hy

private theorem gaps_append_lt : ∀ (A B : List ℝ), WulffPolyGaps (A ++ B) →
    ∀ x ∈ A, ∀ y ∈ B, x < y
  | [], _, _, x, hx => absurd hx (by simp)
  | a :: A, B, h, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · intro y hy
      exact gaps_head_lt x (A ++ B) h y (List.mem_append_right _ hy)
    · exact gaps_append_lt A B (gaps_tail_eq a _ h) x hx

/-- Two entries in order along an admissible list: the later angle is larger, by less than `2π`. -/
private theorem angles_sep (K A B : List (ℝ × ℝ × ℝ)) (hA : WulffPolyAngles (K.map Prod.fst))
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
    exact gaps_append_lt _ _ hg' p.1 (List.mem_map_of_mem hp) q.1 (List.mem_map_of_mem hq)
  have hep : e ≤ p.1 := by
    rcases List.mem_cons.mp hpK with h | h
    · rw [h]
    · exact (gaps_head_lt e l hg p.1 h).le
  have hql := gaps_mem_le_last e l hg q.1 hqK
  exact ⟨hlt, by linarith⟩

/-- Every vertex of a closed walk with nonnegative lengths on admissible directions lies on the
inner side of every edge line. -/
private theorem walk_vertex (K : List (ℝ × ℝ × ℝ)) (hA : WulffPolyAngles (K.map Prod.fst))
    (hy : ∀ k ∈ K, 0 ≤ k.2.2) (hY : wulffPolyYSum K = 0)
    (P Q P' Q' : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ) (h1 : K = P ++ Q) (h2 : K = P' ++ t :: Q') :
    wulffPolyCross (wulffPolyYSum P) (wulffPolyDir t.1) ≤
      wulffPolyCross (wulffPolyYSum P') (wulffPolyDir t.1) := by
  have h0 : wulffPolyCross (wulffPolyYSum K) (wulffPolyDir t.1) = 0 := by
    rw [hY]; simp [wulffPolyCross]
  have hyK : ∀ k ∈ K, 0 ≤ k.2.2 := hy
  rcases List.append_eq_append_iff.mp (h1.symm.trans h2) with ⟨M, hP', hQ⟩ | ⟨N, hP, hQ'⟩
  · -- the vertex comes before edge `t`: `P' = P ++ M`
    have hK : K = P ++ M ++ t :: Q' := by rw [h1, hQ, List.append_assoc]
    have hyM : ∀ m ∈ M, 0 ≤ m.2.2 := fun m hm => hyK m (by rw [hK]; simp [hm])
    have hsepM : ∀ m ∈ M, m.1 < t.1 ∧ t.1 < m.1 + 2 * π := fun m hm =>
      angles_sep K (P ++ M) (t :: Q') hA hK m t (List.mem_append_right _ hm) (by simp)
    rw [hP', ysum_append, cross_add_left]
    suffices 0 ≤ wulffPolyCross (wulffPolyYSum M) (wulffPolyDir t.1) by linarith
    by_cases hall : ∀ m ∈ M, t.1 - π ≤ m.1
    · refine cross_ysum_nonneg _ M fun m hm => mul_nonneg (hyM m hm) ?_
      have := hsepM m hm
      exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hall m hm])
    · push Not at hall
      obtain ⟨m, hm, hm'⟩ := hall
      have hPn : wulffPolyCross (wulffPolyYSum P) (wulffPolyDir t.1) ≤ 0 := by
        refine cross_ysum_nonpos _ P fun p hp => mul_nonpos_of_nonneg_of_nonpos
          (hyK p (by rw [hK]; simp [hp])) ?_
        have s1 := angles_sep K P (M ++ t :: Q') hA (by rw [hK, List.append_assoc]) p m hp
          (by simp [hm])
        have s2 := angles_sep K P (M ++ t :: Q') hA (by rw [hK, List.append_assoc]) p t hp
          (by simp)
        exact sin_nonpos_hi (by linarith) (by linarith)
      have hTn : wulffPolyCross (wulffPolyYSum (t :: Q')) (wulffPolyDir t.1) ≤ 0 := by
        refine cross_ysum_nonpos _ _ fun q hq => mul_nonpos_of_nonneg_of_nonpos
          (hyK q (by rw [hK]; simp [hq])) ?_
        have s1 := angles_sep K (P ++ M) (t :: Q') hA hK m q (List.mem_append_right _ hm) hq
        have s2 : t.1 ≤ q.1 := by
          rcases List.mem_cons.mp hq with rfl | hq
          · exact le_rfl
          · exact (angles_sep K (P ++ M ++ [t]) Q' hA (by rw [hK]; simp) t q (by simp) hq).1.le
        exact sin_nonpos_mid (by linarith) (by linarith)
      rw [hK, cross_ysum_append, cross_ysum_append] at h0
      linarith
  · -- the vertex comes after the start of edge `t`: `P = P' ++ N`
    have hK : K = P' ++ N ++ Q := by rw [h1, hP]
    have hyN : ∀ n ∈ N, 0 ≤ n.2.2 := fun n hn => hyK n (by rw [hK]; simp [hn])
    have hlo : ∀ n ∈ N, t.1 ≤ n.1 := by
      intro n hn
      have hn' : n ∈ t :: Q' := by rw [hQ']; exact List.mem_append_left _ hn
      rcases List.mem_cons.mp hn' with rfl | hq
      · exact le_rfl
      · exact (angles_sep K (P' ++ [t]) Q' hA (by rw [h2]; simp) t n (by simp) hq).1.le
    rw [hP, ysum_append, cross_add_left]
    suffices wulffPolyCross (wulffPolyYSum N) (wulffPolyDir t.1) ≤ 0 by linarith
    by_cases hall : ∀ n ∈ N, n.1 ≤ t.1 + π
    · refine cross_ysum_nonpos _ N fun n hn => mul_nonpos_of_nonneg_of_nonpos (hyN n hn) ?_
      exact sin_nonpos_mid (by linarith [hall n hn]) (by linarith [hlo n hn])
    · push Not at hall
      obtain ⟨n, hn, hn'⟩ := hall
      have htN : t ∈ N := by
        rcases N with _ | ⟨n0, N⟩
        · exact absurd hn (by simp)
        · simp only [List.cons_append, List.cons.injEq] at hQ'
          rw [hQ'.1]; simp
      have hPp : 0 ≤ wulffPolyCross (wulffPolyYSum P') (wulffPolyDir t.1) := by
        refine cross_ysum_nonneg _ P' fun p hp => mul_nonneg (hyK p (by rw [hK]; simp [hp])) ?_
        have s1 := angles_sep K P' (N ++ Q) hA (by rw [hK, List.append_assoc]) p n hp
          (by simp [hn])
        have s2 := angles_sep K P' (N ++ Q) hA (by rw [hK, List.append_assoc]) p t hp
          (by simp [htN])
        exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hQp : 0 ≤ wulffPolyCross (wulffPolyYSum Q) (wulffPolyDir t.1) := by
        refine cross_ysum_nonneg _ Q fun q hq => mul_nonneg (hyK q (by rw [hK]; simp [hq])) ?_
        have s1 := angles_sep K (P' ++ N) Q hA hK n q (List.mem_append_right _ hn) hq
        have s2 := angles_sep K (P' ++ N) Q hA hK t q (List.mem_append_right _ htN) hq
        exact sin_nonneg_lo (by linarith) (by linarith)
      rw [hK, cross_ysum_append, cross_ysum_append] at h0
      linarith

private theorem forall₂_support_iff (R : ℝ → ℝ × ℝ × ℝ → Prop) : ∀ (w : ℝ × ℝ)
    (K : List (ℝ × ℝ × ℝ)),
    List.Forall₂ R (wulffPolySupport w K) K ↔
      ∀ (P Q : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ), K = P ++ t :: Q →
        R (wulffPolyCross (w + wulffPolyYSum P) (wulffPolyDir t.1)) t
  | w, [] => ⟨fun _ P Q t h => absurd h (by simp), fun _ => List.Forall₂.nil⟩
  | w, k :: K => by
    rw [show wulffPolySupport w (k :: K) = wulffPolyCross w (wulffPolyDir k.1) ::
        wulffPolySupport (w + k.2.2 • wulffPolyDir k.1) K from rfl, List.forall₂_cons,
      forall₂_support_iff R _ K]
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

/-- **Support numbers of the Wulff polygon.** The polygon of `wulff_tension_shape` can be chosen
with every vertex in the Wulff set `W`, and each support number `hᵢ` is the maximum of `⟨p, nᵢ⟩`
over `W` (the support function of `W` at `nᵢ`). -/
theorem wulff_tension_support_attained (G : List (ℝ × ℝ)) (hA : WulffPolyAngles (G.map Prod.fst))
    (hγ : ∀ g ∈ G, 0 < g.2) :
    ∃ (w : ℝ × ℝ) (K : List (ℝ × ℝ × ℝ)),
      K.map (fun k => (k.1, k.2.1)) = G ∧ (∀ k ∈ K, 0 ≤ k.2.2) ∧ wulffPolyYSum K = 0 ∧
      0 < wulffPolyShoelace w (wulffPolyEdgesY K) ∧
      List.Forall₂ (fun h k => 0 ≤ h ∧ h ≤ k.2.1 ∧ (0 < k.2.2 → h = k.2.1))
        (wulffPolySupport w K) K ∧
      (∀ P Q : List (ℝ × ℝ × ℝ), K = P ++ Q → w + wulffPolyYSum P ∈ wulffTensionSet G) ∧
      List.Forall₂ (fun h k => IsGreatest
          ((fun p => wulffPolyCross p (wulffPolyDir k.1)) '' wulffTensionSet G) h)
        (wulffPolySupport w K) K := by
  obtain ⟨-, -, -, w, K, hKG, hy, hY, hpos, hK, hiff⟩ := wulff_tension_shape G hA hγ
  have hmap : K.map Prod.fst = G.map Prod.fst := by rw [← hKG, List.map_map]; rfl
  rw [← hmap] at hA
  have hvert : ∀ P Q : List (ℝ × ℝ × ℝ), K = P ++ Q → w + wulffPolyYSum P ∈ wulffTensionSet G := by
    intro P Q hPQ
    rw [hiff, forall₂_support_iff]
    intro P' Q' t hK'
    rw [cross_add_left, cross_add_left]
    have := walk_vertex K hA hy hY P Q P' Q' t hPQ hK'
    linarith
  refine ⟨w, K, hKG, hy, hY, hpos, hK, hvert, ?_⟩
  rw [forall₂_support_iff]
  intro P Q t hK'
  refine ⟨⟨w + wulffPolyYSum P, hvert P (t :: Q) hK', rfl⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  rw [hiff, forall₂_support_iff] at hp
  exact hp P Q t hK'

end Coelestis.Surface
