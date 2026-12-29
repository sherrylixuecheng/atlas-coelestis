import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# SF-09 · Wulff inequality for convex polygons with a finite set of facet normals

**Theory.** Wulff construction in the plane, polygonal (crystalline) version. Fix finitely many edge
directions `dᵢ = (cos φᵢ, sin φᵢ)` with `φ₀ < φ₁ < ⋯ < φₘ₋₁`, consecutive gaps (including the
wrap-around gap `φ₀ + 2π − φₘ₋₁`) in `(0, π)`. A convex polygon traversed counterclockwise with
outward normals among `nᵢ = (sin φᵢ, −cos φᵢ)` has edge vectors `xᵢ dᵢ` with `xᵢ ≥ 0` and
`∑ xᵢ dᵢ = 0`; a zero length means that normal is absent. Let `W` be a second closed polygon with
edge vectors `yᵢ dᵢ` and positive area. Its support numbers are `γᵢ = ⟨wᵢ, nᵢ⟩ = wᵢ × dᵢ`, where
`wᵢ` is the start vertex of edge `i`. The crystalline energy of the competitor is `E = ∑ γᵢ xᵢ`.

**Results.**
* `wulffPolyShoelace_eq_mixed`: for a closed edge list the shoelace sum `∑ vₖ × vₖ₊₁` (twice the
  area) equals `∑_{i<j} xᵢ xⱼ (dᵢ × dⱼ)`.
* `wulffPolyEnergy_eq_mixed`: for closed `x` and `y`, the energy is the mixed form
  `∑_{i<j} xᵢ yⱼ (dᵢ × dⱼ)`, so it is twice the mixed area of the competitor and `W`.
* `wulff_polygon_minkowski`: Minkowski's mixed-area inequality `A(P,W)² ≥ A(P) A(W)` for every pair
  of closed (formal) polygons with these edge directions, `A(W) > 0`.
* `wulff_polygon_energy_sq`: `E² ≥ 4 A(P) A(W)`, the Wulff inequality.
* `wulff_polygon_minimizes`: for competitors of equal area, with `xᵢ ≥ 0` and `γᵢ ≥ 0`, the energy of
  `W` (measured with its own support numbers) does not exceed that of the competitor.

Every convex polygon is covered: if its normals are not all in the list, insert the missing
directions (gaps only shrink) with `yᵢ = 0`; `W` is unchanged and its support number there is the
crystalline extension `h_W(n)`.

**Not covered.** Non-convex competitors (the convex-hull reduction), the equality case
(homothety), identification of `W` with `{x : ⟨x, nᵢ⟩ ≤ γᵢ}` for prescribed `γᵢ`, convex bodies with
curved boundary, and dimension three.

**Proof sketch.** Area is the quadratic form `Q(x) = ∑_{i<j} xᵢ xⱼ (dᵢ × dⱼ)` on closed length
vectors. Cutting a corner `k` with `φₖ₊₁ − φₖ₋₁ < π` writes `dₖ = α dₖ₋₁ + β dₖ₊₁` with
`α, β ≥ 0` and gives `Q_m(x) = Q_{m−1}(x') − c xₖ²`, `c = αβ sin(φₖ₊₁ − φₖ₋₁) ≥ 0`, with the same
correction for the bilinear form. A short algebraic lemma shows that the reverse Cauchy–Schwarz
inequality survives subtracting such a rank-one term. For `m ≥ 5` an interior corner can always be
cut; for `m = 4` either a corner can be cut after a cyclic relabelling, or the directions form a
parallelogram, checked directly; `m = 3` is one-dimensional.

Catalogue: SF-09 (remaining gap "general polygon competitors").

Proof author: Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

/-- Unit edge direction at angle `φ`. An edge traversed counterclockwise in this direction has
outward normal `(sin φ, -cos φ)`. -/
noncomputable def wulffPolyDir (φ : ℝ) : ℝ × ℝ := (cos φ, sin φ)

/-- Planar cross product `u × v`. -/
def wulffPolyCross (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- Entries `(φᵢ, xᵢ, yᵢ)`: sum of the edge vectors `xᵢ dᵢ`. -/
noncomputable def wulffPolyXSum (T : List (ℝ × ℝ × ℝ)) : ℝ × ℝ :=
  (T.map fun t => t.2.1 • wulffPolyDir t.1).sum

/-- Sum of the edge vectors `yᵢ dᵢ`. -/
noncomputable def wulffPolyYSum (T : List (ℝ × ℝ × ℝ)) : ℝ × ℝ :=
  (T.map fun t => t.2.2 • wulffPolyDir t.1).sum

/-- The form `∑_{i<j} xᵢ yⱼ (dᵢ × dⱼ)`. -/
noncomputable def wulffPolyMixed : List (ℝ × ℝ × ℝ) → ℝ
  | [] => 0
  | t :: T => t.2.1 * wulffPolyCross (wulffPolyDir t.1) (wulffPolyYSum T) + wulffPolyMixed T

/-- Use the `x` lengths in both slots. -/
def wulffPolyDiagX (T : List (ℝ × ℝ × ℝ)) : List (ℝ × ℝ × ℝ) :=
  T.map fun t => (t.1, t.2.1, t.2.1)

/-- Use the `y` lengths in both slots. -/
def wulffPolyDiagY (T : List (ℝ × ℝ × ℝ)) : List (ℝ × ℝ × ℝ) :=
  T.map fun t => (t.1, t.2.2, t.2.2)

/-- Exchange the two length slots. -/
def wulffPolySwap (T : List (ℝ × ℝ × ℝ)) : List (ℝ × ℝ × ℝ) :=
  T.map fun t => (t.1, t.2.2, t.2.1)

/-- Consecutive angles increase by a gap in `(0, π)`. -/
def WulffPolyGaps : List ℝ → Prop
  | a :: b :: l => (a < b ∧ b - a < π) ∧ WulffPolyGaps (b :: l)
  | _ => True

/-- Last entry of `a :: l`. -/
def wulffPolyLast : ℝ → List ℝ → ℝ
  | a, [] => a
  | _, b :: l => wulffPolyLast b l

/-- Admissible facet angles: increasing with gaps in `(0, π)`, and total span in `(π, 2π)`, so the
wrap-around gap is also in `(0, π)`. -/
def WulffPolyAngles : List ℝ → Prop
  | [] => False
  | a :: l => WulffPolyGaps (a :: l) ∧ π < wulffPolyLast a l - a ∧ wulffPolyLast a l - a < 2 * π

/-- Edge vectors `xᵢ dᵢ` of the competitor polygon. -/
noncomputable def wulffPolyEdgesX (T : List (ℝ × ℝ × ℝ)) : List (ℝ × ℝ) :=
  T.map fun t => t.2.1 • wulffPolyDir t.1

/-- Edge vectors `yᵢ dᵢ` of the Wulff polygon. -/
noncomputable def wulffPolyEdgesY (T : List (ℝ × ℝ × ℝ)) : List (ℝ × ℝ) :=
  T.map fun t => t.2.2 • wulffPolyDir t.1

/-- Shoelace sum `∑ₖ vₖ × vₖ₊₁` of the polygon with first vertex `v` and successive edge vectors;
for a closed edge list it is twice the enclosed signed area. -/
def wulffPolyShoelace : ℝ × ℝ → List (ℝ × ℝ) → ℝ
  | _, [] => 0
  | v, e :: E => wulffPolyCross v (v + e) + wulffPolyShoelace (v + e) E

/-- Support numbers `γᵢ = wᵢ × dᵢ = ⟨wᵢ, nᵢ⟩` of the Wulff polygon with first vertex `w` and edge
vectors `yᵢ dᵢ`, where `wᵢ` is the start vertex of edge `i`. -/
noncomputable def wulffPolySupport : ℝ × ℝ → List (ℝ × ℝ × ℝ) → List ℝ
  | _, [] => []
  | w, t :: T => wulffPolyCross w (wulffPolyDir t.1) :: wulffPolySupport (w + t.2.2 • wulffPolyDir t.1) T

/-- Crystalline energy `∑ γᵢ xᵢ` of the competitor with edge lengths `xᵢ`. -/
noncomputable def wulffPolyEnergy (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) : ℝ :=
  (List.zipWith (· * ·) (wulffPolySupport w T) (T.map fun t => t.2.1)).sum

/-! ### Elementary identities -/

theorem xsum_nil : wulffPolyXSum [] = 0 := by simp [wulffPolyXSum]

theorem ysum_nil : wulffPolyYSum [] = 0 := by simp [wulffPolyYSum]

theorem xsum_cons (t : ℝ × ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) :
    wulffPolyXSum (t :: T) = t.2.1 • wulffPolyDir t.1 + wulffPolyXSum T := by
  simp [wulffPolyXSum]

theorem ysum_cons (t : ℝ × ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) :
    wulffPolyYSum (t :: T) = t.2.2 • wulffPolyDir t.1 + wulffPolyYSum T := by
  simp [wulffPolyYSum]

private theorem xsum_append (L₁ L₂ : List (ℝ × ℝ × ℝ)) :
    wulffPolyXSum (L₁ ++ L₂) = wulffPolyXSum L₁ + wulffPolyXSum L₂ := by
  simp [wulffPolyXSum]

theorem ysum_append (L₁ L₂ : List (ℝ × ℝ × ℝ)) :
    wulffPolyYSum (L₁ ++ L₂) = wulffPolyYSum L₁ + wulffPolyYSum L₂ := by
  simp [wulffPolyYSum]

theorem mixed_nil : wulffPolyMixed [] = 0 := rfl

theorem mixed_cons (t : ℝ × ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) :
    wulffPolyMixed (t :: T) =
      t.2.1 * wulffPolyCross (wulffPolyDir t.1) (wulffPolyYSum T) + wulffPolyMixed T := rfl

theorem diagX_nil : wulffPolyDiagX [] = [] := rfl

theorem diagY_nil : wulffPolyDiagY [] = [] := rfl

theorem diagX_cons (t : ℝ × ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) :
    wulffPolyDiagX (t :: T) = (t.1, t.2.1, t.2.1) :: wulffPolyDiagX T := rfl

theorem diagY_cons (t : ℝ × ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) :
    wulffPolyDiagY (t :: T) = (t.1, t.2.2, t.2.2) :: wulffPolyDiagY T := rfl

private theorem swap_cons (t : ℝ × ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) :
    wulffPolySwap (t :: T) = (t.1, t.2.2, t.2.1) :: wulffPolySwap T := rfl

theorem xsum_diagX (T : List (ℝ × ℝ × ℝ)) :
    wulffPolyXSum (wulffPolyDiagX T) = wulffPolyXSum T := by
  induction T with
  | nil => rfl
  | cons t T ih => rw [diagX_cons, xsum_cons, xsum_cons, ih]

theorem ysum_diagX (T : List (ℝ × ℝ × ℝ)) :
    wulffPolyYSum (wulffPolyDiagX T) = wulffPolyXSum T := by
  induction T with
  | nil => rfl
  | cons t T ih => rw [diagX_cons, ysum_cons, xsum_cons, ih]

theorem xsum_diagY (T : List (ℝ × ℝ × ℝ)) :
    wulffPolyXSum (wulffPolyDiagY T) = wulffPolyYSum T := by
  induction T with
  | nil => rfl
  | cons t T ih => rw [diagY_cons, xsum_cons, ysum_cons, ih]

theorem ysum_diagY (T : List (ℝ × ℝ × ℝ)) :
    wulffPolyYSum (wulffPolyDiagY T) = wulffPolyYSum T := by
  induction T with
  | nil => rfl
  | cons t T ih => rw [diagY_cons, ysum_cons, ysum_cons, ih]

private theorem ysum_swap (T : List (ℝ × ℝ × ℝ)) :
    wulffPolyYSum (wulffPolySwap T) = wulffPolyXSum T := by
  induction T with
  | nil => rfl
  | cons t T ih => rw [swap_cons, ysum_cons, xsum_cons, ih]

theorem swap_diagY (T : List (ℝ × ℝ × ℝ)) :
    wulffPolySwap (wulffPolyDiagY T) = wulffPolyDiagY T := by
  induction T with
  | nil => rfl
  | cons t T ih => rw [diagY_cons, swap_cons, ih]

private theorem mixed_append (L₁ L₂ : List (ℝ × ℝ × ℝ)) :
    wulffPolyMixed (L₁ ++ L₂) = wulffPolyMixed L₁ + wulffPolyMixed L₂ +
      wulffPolyCross (wulffPolyXSum L₁) (wulffPolyYSum L₂) := by
  induction L₁ with
  | nil => simp [mixed_nil, xsum_nil, wulffPolyCross]
  | cons t L ih =>
    rw [List.cons_append, mixed_cons, mixed_cons, ih, ysum_append, xsum_cons]
    simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    ring

/-- The form is symmetric up to the cross product of the two closure sums. -/
private theorem mixed_sub_swap (T : List (ℝ × ℝ × ℝ)) :
    wulffPolyMixed T - wulffPolyMixed (wulffPolySwap T) =
      wulffPolyCross (wulffPolyXSum T) (wulffPolyYSum T) := by
  induction T with
  | nil => simp [mixed_nil, xsum_nil, wulffPolySwap, wulffPolyCross]
  | cons t T ih =>
    rw [swap_cons, mixed_cons, mixed_cons, ysum_swap, xsum_cons, ysum_cons]
    simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at ih ⊢
    linear_combination ih

/-! ### Corner cutting and cyclic relabelling -/

theorem mixed_cut (pre post : List (ℝ × ℝ × ℝ)) (a b c xa ya xb yb xc yc α β : ℝ)
    (hcos : cos b = α * cos a + β * cos c) (hsin : sin b = α * sin a + β * sin c) :
    wulffPolyMixed (pre ++ (a, xa, ya) :: (b, xb, yb) :: (c, xc, yc) :: post) +
        α * β * sin (c - a) * xb * yb =
      wulffPolyMixed (pre ++ (a, xa + α * xb, ya + α * yb) :: (c, xc + β * xb, yc + β * yb) :: post) := by
  rw [mixed_append, mixed_append]
  simp only [mixed_cons, ysum_cons, wulffPolyCross, wulffPolyDir, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [hcos, hsin, sin_sub]
  ring

theorem xsum_cut (pre post : List (ℝ × ℝ × ℝ)) (a b c xa ya xb yb xc yc α β : ℝ)
    (hcos : cos b = α * cos a + β * cos c) (hsin : sin b = α * sin a + β * sin c) :
    wulffPolyXSum (pre ++ (a, xa, ya) :: (b, xb, yb) :: (c, xc, yc) :: post) =
      wulffPolyXSum (pre ++ (a, xa + α * xb, ya + α * yb) :: (c, xc + β * xb, yc + β * yb) :: post) := by
  simp only [xsum_append, xsum_cons, wulffPolyDir]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rw [hcos]
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [hsin]
    ring

theorem ysum_cut (pre post : List (ℝ × ℝ × ℝ)) (a b c xa ya xb yb xc yc α β : ℝ)
    (hcos : cos b = α * cos a + β * cos c) (hsin : sin b = α * sin a + β * sin c) :
    wulffPolyYSum (pre ++ (a, xa, ya) :: (b, xb, yb) :: (c, xc, yc) :: post) =
      wulffPolyYSum (pre ++ (a, xa + α * xb, ya + α * yb) :: (c, xc + β * xb, yc + β * yb) :: post) := by
  simp only [ysum_append, ysum_cons, wulffPolyDir]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rw [hcos]
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [hsin]
    ring

theorem xsum_rotate (φ φ' x y : ℝ) (S : List (ℝ × ℝ × ℝ)) (hφ : φ' = φ + 2 * π) :
    wulffPolyXSum (S ++ [(φ', x, y)]) = wulffPolyXSum ((φ, x, y) :: S) := by
  subst hφ
  simp only [xsum_append, xsum_cons, xsum_nil, wulffPolyDir, cos_add_two_pi, sin_add_two_pi,
    add_zero]
  exact add_comm _ _

theorem ysum_rotate (φ φ' x y : ℝ) (S : List (ℝ × ℝ × ℝ)) (hφ : φ' = φ + 2 * π) :
    wulffPolyYSum (S ++ [(φ', x, y)]) = wulffPolyYSum ((φ, x, y) :: S) := by
  subst hφ
  simp only [ysum_append, ysum_cons, ysum_nil, wulffPolyDir, cos_add_two_pi, sin_add_two_pi,
    add_zero]
  exact add_comm _ _

theorem mixed_rotate (φ φ' x y : ℝ) (S : List (ℝ × ℝ × ℝ)) (hφ : φ' = φ + 2 * π)
    (hX : wulffPolyXSum ((φ, x, y) :: S) = 0) (hY : wulffPolyYSum ((φ, x, y) :: S) = 0) :
    wulffPolyMixed (S ++ [(φ', x, y)]) = wulffPolyMixed ((φ, x, y) :: S) := by
  subst hφ
  rw [xsum_cons] at hX
  rw [ysum_cons] at hY
  have hX1 := congrArg Prod.fst hX
  have hX2 := congrArg Prod.snd hX
  have hY1 := congrArg Prod.fst hY
  have hY2 := congrArg Prod.snd hY
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, wulffPolyDir,
    Prod.fst_zero, Prod.snd_zero] at hX1 hX2 hY1 hY2
  rw [mixed_append, mixed_cons, mixed_cons, mixed_nil, ysum_cons, ysum_nil]
  simp only [wulffPolyCross, wulffPolyDir, cos_add_two_pi, sin_add_two_pi, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero]
  linear_combination (y * sin φ) * hX1 - (y * cos φ) * hX2 - (x * cos φ) * hY2 +
    (x * sin φ) * hY1

/-- A direction strictly inside an angle smaller than `π` is a nonnegative combination of the two
bounding directions. -/
private theorem dir_between {a b c : ℝ} (hab : a < b) (hbc : b < c) (hca : c - a < π) :
    ∃ α β : ℝ, cos b = α * cos a + β * cos c ∧ sin b = α * sin a + β * sin c ∧
      0 ≤ α * β * sin (c - a) := by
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
  · exact mul_nonneg (mul_nonneg (div_nonneg h1.le hs.le) (div_nonneg h2.le hs.le)) hs.le

/-! ### The reverse Cauchy–Schwarz inequality -/

/-- Subtracting a nonnegative rank-one term preserves the reverse Cauchy–Schwarz inequality. -/
private theorem lorentz_step {X Y B X' Y' B' p q k : ℝ} (hk : 0 ≤ k)
    (hX : X + k * p * p = X') (hY : Y + k * q * q = Y') (hB : B + k * p * q = B')
    (hYpos : 0 < Y) (hIH : 0 < Y' → X' * Y' ≤ B' ^ 2) : X * Y ≤ B ^ 2 := by
  have hkq : 0 ≤ k * q * q := by rw [mul_assoc]; exact mul_nonneg hk (mul_self_nonneg q)
  have hY' : 0 < Y' := by linarith
  have hI := hIH hY'
  have key : Y' * (B ^ 2 - X * Y) = (B' ^ 2 - X' * Y') * Y + k * (Y' * p - q * B') ^ 2 := by
    subst hX hY hB; ring
  have h0 : Y' * 0 ≤ Y' * (B ^ 2 - X * Y) := by
    rw [mul_zero, key]
    exact add_nonneg (mul_nonneg (by linarith) hYpos.le) (mul_nonneg hk (sq_nonneg _))
  have := le_of_mul_le_mul_left h0 hY'
  linarith

private theorem lorentz_cut (pre post : List (ℝ × ℝ × ℝ)) (a b c xa ya xb yb xc yc α β : ℝ)
    (hcos : cos b = α * cos a + β * cos c) (hsin : sin b = α * sin a + β * sin c)
    (hcoef : 0 ≤ α * β * sin (c - a))
    (hpos : 0 < wulffPolyMixed (wulffPolyDiagY (pre ++ (a, xa, ya) :: (b, xb, yb) :: (c, xc, yc) :: post)))
    (hIH : 0 < wulffPolyMixed (wulffPolyDiagY
        (pre ++ (a, xa + α * xb, ya + α * yb) :: (c, xc + β * xb, yc + β * yb) :: post)) →
      wulffPolyMixed (wulffPolyDiagX
          (pre ++ (a, xa + α * xb, ya + α * yb) :: (c, xc + β * xb, yc + β * yb) :: post)) *
        wulffPolyMixed (wulffPolyDiagY
          (pre ++ (a, xa + α * xb, ya + α * yb) :: (c, xc + β * xb, yc + β * yb) :: post)) ≤
      wulffPolyMixed (pre ++ (a, xa + α * xb, ya + α * yb) :: (c, xc + β * xb, yc + β * yb) :: post) ^ 2) :
    wulffPolyMixed (wulffPolyDiagX (pre ++ (a, xa, ya) :: (b, xb, yb) :: (c, xc, yc) :: post)) *
        wulffPolyMixed (wulffPolyDiagY (pre ++ (a, xa, ya) :: (b, xb, yb) :: (c, xc, yc) :: post)) ≤
      wulffPolyMixed (pre ++ (a, xa, ya) :: (b, xb, yb) :: (c, xc, yc) :: post) ^ 2 := by
  have hB := mixed_cut pre post a b c xa ya xb yb xc yc α β hcos hsin
  have hX := mixed_cut (wulffPolyDiagX pre) (wulffPolyDiagX post) a b c xa xa xb xb xc xc α β
    hcos hsin
  have hY := mixed_cut (wulffPolyDiagY pre) (wulffPolyDiagY post) a b c ya ya yb yb yc yc α β
    hcos hsin
  have eX : ∀ (u v w : ℝ × ℝ × ℝ) (L : List (ℝ × ℝ × ℝ)),
      wulffPolyDiagX (pre ++ u :: v :: w :: L) =
        wulffPolyDiagX pre ++ (u.1, u.2.1, u.2.1) :: (v.1, v.2.1, v.2.1) :: (w.1, w.2.1, w.2.1) ::
          wulffPolyDiagX L := by
    intro u v w L; simp [wulffPolyDiagX]
  have eY : ∀ (u v w : ℝ × ℝ × ℝ) (L : List (ℝ × ℝ × ℝ)),
      wulffPolyDiagY (pre ++ u :: v :: w :: L) =
        wulffPolyDiagY pre ++ (u.1, u.2.2, u.2.2) :: (v.1, v.2.2, v.2.2) :: (w.1, w.2.2, w.2.2) ::
          wulffPolyDiagY L := by
    intro u v w L; simp [wulffPolyDiagY]
  have eX2 : ∀ (u w : ℝ × ℝ × ℝ) (L : List (ℝ × ℝ × ℝ)),
      wulffPolyDiagX (pre ++ u :: w :: L) =
        wulffPolyDiagX pre ++ (u.1, u.2.1, u.2.1) :: (w.1, w.2.1, w.2.1) :: wulffPolyDiagX L := by
    intro u w L; simp [wulffPolyDiagX]
  have eY2 : ∀ (u w : ℝ × ℝ × ℝ) (L : List (ℝ × ℝ × ℝ)),
      wulffPolyDiagY (pre ++ u :: w :: L) =
        wulffPolyDiagY pre ++ (u.1, u.2.2, u.2.2) :: (w.1, w.2.2, w.2.2) :: wulffPolyDiagY L := by
    intro u w L; simp [wulffPolyDiagY]
  rw [eX, eY]
  rw [eY] at hpos
  rw [eX2, eY2] at hIH
  exact lorentz_step hcoef hX hY hB hpos hIH

/-! ### Base cases -/

private theorem three_alg {p0 q0 p1 q1 p2 q2 x0 x1 x2 y0 y1 y2 Fx Fy F : ℝ}
    (h12 : p1 * q2 - q1 * p2 ≠ 0)
    (hx1 : x0 * p0 + x1 * p1 + x2 * p2 = 0) (hx2 : x0 * q0 + x1 * q1 + x2 * q2 = 0)
    (hy1 : y0 * p0 + y1 * p1 + y2 * p2 = 0) (hy2 : y0 * q0 + y1 * q1 + y2 * q2 = 0)
    (hFx : Fx = x0 * x1 * (p0 * q1 - q0 * p1) + x0 * x2 * (p0 * q2 - q0 * p2) +
      x1 * x2 * (p1 * q2 - q1 * p2))
    (hFy : Fy = y0 * y1 * (p0 * q1 - q0 * p1) + y0 * y2 * (p0 * q2 - q0 * p2) +
      y1 * y2 * (p1 * q2 - q1 * p2))
    (hF : F = x0 * y1 * (p0 * q1 - q0 * p1) + x0 * y2 * (p0 * q2 - q0 * p2) +
      x1 * y2 * (p1 * q2 - q1 * p2)) :
    Fx * Fy ≤ F ^ 2 := by
  have R1x : x0 * (p0 * q2 - q0 * p2) + x1 * (p1 * q2 - q1 * p2) = 0 := by
    linear_combination q2 * hx1 - p2 * hx2
  have R1y : y0 * (p0 * q2 - q0 * p2) + y1 * (p1 * q2 - q1 * p2) = 0 := by
    linear_combination q2 * hy1 - p2 * hy2
  set c01 := p0 * q1 - q0 * p1
  set c02 := p0 * q2 - q0 * p2
  set c12 := p1 * q2 - q1 * p2
  have eF : c12 * F = -(c01 * c02) * x0 * y0 := by
    rw [hF]; linear_combination x0 * c01 * R1y + y2 * c12 * R1x
  have eFx : c12 * Fx = -(c01 * c02) * x0 * x0 := by
    rw [hFx]; linear_combination x0 * c01 * R1x + x2 * c12 * R1x
  have eFy : c12 * Fy = -(c01 * c02) * y0 * y0 := by
    rw [hFy]; linear_combination y0 * c01 * R1y + y2 * c12 * R1y
  have key : c12 ^ 2 * (Fx * Fy - F ^ 2) = 0 := by
    linear_combination (c12 * Fy) * eFx + (-(c01 * c02) * x0 * x0) * eFy -
      (c12 * F + -(c01 * c02) * x0 * y0) * eF
  have h := (mul_eq_zero.mp key).resolve_left (pow_ne_zero 2 h12)
  linarith

private theorem lorentz_three (a0 a1 a2 x0 y0 x1 y1 x2 y2 : ℝ) (h12 : sin (a2 - a1) ≠ 0)
    (hX : wulffPolyXSum [(a0, x0, y0), (a1, x1, y1), (a2, x2, y2)] = 0)
    (hY : wulffPolyYSum [(a0, x0, y0), (a1, x1, y1), (a2, x2, y2)] = 0) :
    wulffPolyMixed (wulffPolyDiagX [(a0, x0, y0), (a1, x1, y1), (a2, x2, y2)]) *
        wulffPolyMixed (wulffPolyDiagY [(a0, x0, y0), (a1, x1, y1), (a2, x2, y2)]) ≤
      wulffPolyMixed [(a0, x0, y0), (a1, x1, y1), (a2, x2, y2)] ^ 2 := by
  have hx1 := congrArg Prod.fst hX
  have hx2 := congrArg Prod.snd hX
  have hy1 := congrArg Prod.fst hY
  have hy2 := congrArg Prod.snd hY
  simp only [xsum_cons, ysum_cons, xsum_nil, ysum_nil, wulffPolyDir, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at hx1 hx2 hy1 hy2
  rw [sin_sub] at h12
  refine three_alg (p0 := cos a0) (q0 := sin a0) (p1 := cos a1) (q1 := sin a1) (p2 := cos a2)
    (q2 := sin a2) (x0 := x0) (x1 := x1) (x2 := x2) (y0 := y0) (y1 := y1) (y2 := y2)
    (fun h => h12 (by linear_combination h)) (by linear_combination hx1)
    (by linear_combination hx2) (by linear_combination hy1) (by linear_combination hy2) ?_ ?_ ?_
  all_goals
    simp only [diagX_cons, diagY_cons, diagX_nil, diagY_nil, mixed_cons, mixed_nil, ysum_cons, ysum_nil, wulffPolyCross,
      wulffPolyDir, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero]
    ring

private theorem four_alg {p0 q0 p1 q1 x0 x1 x2 x3 y0 y1 y2 y3 Fx Fy F : ℝ}
    (hc : p0 * q1 - q0 * p1 ≠ 0)
    (hx1 : x0 * p0 + x1 * p1 - x2 * p0 - x3 * p1 = 0)
    (hx2 : x0 * q0 + x1 * q1 - x2 * q0 - x3 * q1 = 0)
    (hy1 : y0 * p0 + y1 * p1 - y2 * p0 - y3 * p1 = 0)
    (hy2 : y0 * q0 + y1 * q1 - y2 * q0 - y3 * q1 = 0)
    (hFx : Fx = (p0 * q1 - q0 * p1) * (x0 * x1 - x0 * x3 + x1 * x2 + x2 * x3))
    (hFy : Fy = (p0 * q1 - q0 * p1) * (y0 * y1 - y0 * y3 + y1 * y2 + y2 * y3))
    (hF : F = (p0 * q1 - q0 * p1) * (x0 * y1 - x0 * y3 + x1 * y2 + x2 * y3)) :
    Fx * Fy ≤ F ^ 2 := by
  set c := p0 * q1 - q0 * p1
  have e02 : (x0 - x2) * c = 0 := by linear_combination q1 * hx1 - p1 * hx2
  have e13 : (x1 - x3) * c = 0 := by linear_combination p0 * hx2 - q0 * hx1
  have f02 : (y0 - y2) * c = 0 := by linear_combination q1 * hy1 - p1 * hy2
  have f13 : (y1 - y3) * c = 0 := by linear_combination p0 * hy2 - q0 * hy1
  have g02 := (mul_eq_zero.mp e02).resolve_right hc
  have g13 := (mul_eq_zero.mp e13).resolve_right hc
  have k02 := (mul_eq_zero.mp f02).resolve_right hc
  have k13 := (mul_eq_zero.mp f13).resolve_right hc
  have hx2' : x2 = x0 := by linarith
  have hx3' : x3 = x1 := by linarith
  have hy2' : y2 = y0 := by linarith
  have hy3' : y3 = y1 := by linarith
  rw [hFx, hFy, hF, hx2', hx3', hy2', hy3']
  nlinarith [sq_nonneg (c * (x1 * y0 - x0 * y1))]

private theorem lorentz_para (a0 a1 x0 y0 x1 y1 x2 y2 x3 y3 : ℝ) (hc : sin (a1 - a0) ≠ 0)
    (hX : wulffPolyXSum [(a0, x0, y0), (a1, x1, y1), (a0 + π, x2, y2), (a1 + π, x3, y3)] = 0)
    (hY : wulffPolyYSum [(a0, x0, y0), (a1, x1, y1), (a0 + π, x2, y2), (a1 + π, x3, y3)] = 0) :
    wulffPolyMixed (wulffPolyDiagX
        [(a0, x0, y0), (a1, x1, y1), (a0 + π, x2, y2), (a1 + π, x3, y3)]) *
        wulffPolyMixed (wulffPolyDiagY
          [(a0, x0, y0), (a1, x1, y1), (a0 + π, x2, y2), (a1 + π, x3, y3)]) ≤
      wulffPolyMixed [(a0, x0, y0), (a1, x1, y1), (a0 + π, x2, y2), (a1 + π, x3, y3)] ^ 2 := by
  have hx1 := congrArg Prod.fst hX
  have hx2 := congrArg Prod.snd hX
  have hy1 := congrArg Prod.fst hY
  have hy2 := congrArg Prod.snd hY
  simp only [xsum_cons, ysum_cons, xsum_nil, ysum_nil, wulffPolyDir, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero, cos_add_pi,
    sin_add_pi] at hx1 hx2 hy1 hy2
  rw [sin_sub] at hc
  refine four_alg (p0 := cos a0) (q0 := sin a0) (p1 := cos a1) (q1 := sin a1)
    (x0 := x0) (x1 := x1) (x2 := x2) (x3 := x3) (y0 := y0) (y1 := y1) (y2 := y2) (y3 := y3)
    (fun h => hc (by linear_combination h)) (by linear_combination hx1)
    (by linear_combination hx2) (by linear_combination hy1) (by linear_combination hy2) ?_ ?_ ?_
  all_goals
    simp only [diagX_cons, diagY_cons, diagX_nil, diagY_nil, mixed_cons, mixed_nil, ysum_cons, ysum_nil, wulffPolyCross,
      wulffPolyDir, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero, cos_add_pi, sin_add_pi]
    ring

/-! ### Angle bookkeeping -/

theorem gaps_le_last : ∀ (l : List ℝ) (e : ℝ), WulffPolyGaps (e :: l) → e ≤ wulffPolyLast e l
  | [], e, _ => le_refl e
  | b :: l, e, h => by
    have hb := gaps_le_last l b h.2
    exact le_trans h.1.1.le hb

/-! ### Minkowski's inequality -/

private theorem minkowski_aux : ∀ (n : ℕ) (T : List (ℝ × ℝ × ℝ)), T.length ≤ n →
    WulffPolyAngles (T.map Prod.fst) → wulffPolyXSum T = 0 → wulffPolyYSum T = 0 →
    0 < wulffPolyMixed (wulffPolyDiagY T) →
    wulffPolyMixed (wulffPolyDiagX T) * wulffPolyMixed (wulffPolyDiagY T) ≤ wulffPolyMixed T ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro T hlen hA _ _ _
    rcases T with _ | ⟨t, T⟩
    · exact absurd hA (by simp [WulffPolyAngles])
    · simp at hlen
  | succ n ih =>
    intro T hlen hA hX hY hW
    rcases T with _ | ⟨⟨a0, x0, y0⟩, _ | ⟨⟨a1, x1, y1⟩, _ | ⟨⟨a2, x2, y2⟩, _ | ⟨⟨a3, x3, y3⟩,
      _ | ⟨⟨a4, x4, y4⟩, rest⟩⟩⟩⟩⟩
    · exact absurd hA (by simp [WulffPolyAngles])
    · simp only [List.map_cons, List.map_nil, WulffPolyAngles, wulffPolyLast] at hA
      linarith [hA.2.1, pi_pos]
    · simp only [List.map_cons, List.map_nil, WulffPolyAngles, WulffPolyGaps, wulffPolyLast] at hA
      linarith [hA.1.1.2, hA.2.1]
    · simp only [List.map_cons, List.map_nil, WulffPolyAngles, WulffPolyGaps, wulffPolyLast] at hA
      obtain ⟨⟨⟨-, -⟩, ⟨h12, g12⟩, -⟩, -, -⟩ := hA
      exact lorentz_three a0 a1 a2 x0 y0 x1 y1 x2 y2
        (sin_pos_of_pos_of_lt_pi (by linarith) g12).ne' hX hY
    · simp only [List.map_cons, List.map_nil, WulffPolyAngles, WulffPolyGaps, wulffPolyLast] at hA
      obtain ⟨⟨⟨h01, g01⟩, ⟨h12, g12⟩, ⟨h23, g23⟩, -⟩, s1, s2⟩ := hA
      have hn : 3 ≤ n := by simp only [List.length_cons, List.length_nil] at hlen; omega
      by_cases c1 : a2 - a0 < π
      · obtain ⟨α, β, hcos, hsin, hcoef⟩ := dir_between (by linarith : a0 < a1) h12 c1
        refine lorentz_cut [] [(a3, x3, y3)] a0 a1 a2 x0 y0 x1 y1 x2 y2 α β hcos hsin hcoef hW
          (fun hpos => ih _ (by simp only [List.length_cons, List.length_nil, List.nil_append]; omega) ?_ ?_ ?_ hpos)
        · simp only [List.nil_append, List.map_cons, List.map_nil, WulffPolyAngles, WulffPolyGaps,
            wulffPolyLast]
          exact ⟨⟨⟨by linarith, c1⟩, ⟨h23, g23⟩, trivial⟩, s1, s2⟩
        · exact (xsum_cut [] _ a0 a1 a2 x0 y0 x1 y1 x2 y2 α β hcos hsin).symm.trans hX
        · exact (ysum_cut [] _ a0 a1 a2 x0 y0 x1 y1 x2 y2 α β hcos hsin).symm.trans hY
      by_cases c2 : a3 - a1 < π
      · obtain ⟨α, β, hcos, hsin, hcoef⟩ := dir_between h12 h23 c2
        refine lorentz_cut [(a0, x0, y0)] [] a1 a2 a3 x1 y1 x2 y2 x3 y3 α β hcos hsin hcoef hW
          (fun hpos => ih _ (by simp only [List.length_cons, List.length_nil, List.nil_append, List.cons_append]; omega) ?_ ?_ ?_ hpos)
        · simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
            WulffPolyAngles, WulffPolyGaps, wulffPolyLast]
          exact ⟨⟨⟨h01, g01⟩, ⟨by linarith, c2⟩, trivial⟩, s1, s2⟩
        · exact (xsum_cut [(a0, x0, y0)] [] a1 a2 a3 x1 y1 x2 y2 x3 y3 α β hcos hsin).symm.trans hX
        · exact (ysum_cut [(a0, x0, y0)] [] a1 a2 a3 x1 y1 x2 y2 x3 y3 α β hcos hsin).symm.trans hY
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
        obtain ⟨α, β, hcos, hsin, hcoef⟩ :=
          dir_between h23 (by linarith : a3 < a0 + 2 * π) (by linarith : a0 + 2 * π - a2 < π)
        have key := lorentz_cut [(a1, x1, y1)] [] a2 a3 (a0 + 2 * π) x2 y2 x3 y3 x0 y0 α β hcos
          hsin hcoef hW' (fun hpos => ih _
            (by simp only [List.length_cons, List.length_nil, List.nil_append, List.cons_append]
                omega)
            (by
              simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
                WulffPolyAngles, WulffPolyGaps, wulffPolyLast]
              exact ⟨⟨⟨h12, g12⟩, ⟨by linarith, by linarith⟩, trivial⟩, by linarith, by linarith⟩)
            ((xsum_cut [(a1, x1, y1)] [] a2 a3 (a0 + 2 * π) x2 y2 x3 y3 x0 y0 α β hcos
              hsin).symm.trans rX)
            ((ysum_cut [(a1, x1, y1)] [] a2 a3 (a0 + 2 * π) x2 y2 x3 y3 x0 y0 α β hcos
              hsin).symm.trans rY) hpos)
        calc wulffPolyMixed (wulffPolyDiagX ((a0, x0, y0) :: S)) *
              wulffPolyMixed (wulffPolyDiagY ((a0, x0, y0) :: S))
            = wulffPolyMixed (wulffPolyDiagX (S ++ [(a0 + 2 * π, x0, y0)])) *
              wulffPolyMixed (wulffPolyDiagY (S ++ [(a0 + 2 * π, x0, y0)])) := by rw [rFx, rFy]
          _ ≤ wulffPolyMixed (S ++ [(a0 + 2 * π, x0, y0)]) ^ 2 := key
          _ = wulffPolyMixed ((a0, x0, y0) :: S) ^ 2 := by rw [rF]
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
        obtain ⟨α, β, hcos, hsin, hcoef⟩ :=
          dir_between (by linarith : a3 - 2 * π < a0) h01 (by linarith : a1 - (a3 - 2 * π) < π)
        have key := lorentz_cut [] [(a2, x2, y2)] (a3 - 2 * π) a0 a1 x3 y3 x0 y0 x1 y1 α β hcos
          hsin hcoef hW' (fun hpos => ih _
            (by simp only [List.length_cons, List.length_nil, List.nil_append]
                omega)
            (by
              simp only [List.nil_append, List.map_cons, List.map_nil,
                WulffPolyAngles, WulffPolyGaps, wulffPolyLast]
              exact ⟨⟨⟨by linarith, by linarith⟩, ⟨h12, g12⟩, trivial⟩, by linarith, by linarith⟩)
            ((xsum_cut [] [(a2, x2, y2)] (a3 - 2 * π) a0 a1 x3 y3 x0 y0 x1 y1 α β hcos
              hsin).symm.trans rX)
            ((ysum_cut [] [(a2, x2, y2)] (a3 - 2 * π) a0 a1 x3 y3 x0 y0 x1 y1 α β hcos
              hsin).symm.trans rY) hpos)
        calc wulffPolyMixed (wulffPolyDiagX (S ++ [(a3, x3, y3)])) *
              wulffPolyMixed (wulffPolyDiagY (S ++ [(a3, x3, y3)]))
            = wulffPolyMixed (wulffPolyDiagX ((a3 - 2 * π, x3, y3) :: S)) *
              wulffPolyMixed (wulffPolyDiagY ((a3 - 2 * π, x3, y3) :: S)) := by rw [rFx, rFy]
          _ ≤ wulffPolyMixed ((a3 - 2 * π, x3, y3) :: S) ^ 2 := key
          _ = wulffPolyMixed (S ++ [(a3, x3, y3)]) ^ 2 := by rw [rF]
      -- the remaining configuration is a parallelogram
      have e2 : a2 = a0 + π := by linarith
      have e3 : a3 = a1 + π := by linarith
      subst e2 e3
      exact lorentz_para a0 a1 x0 y0 x1 y1 x2 y2 x3 y3
        (sin_pos_of_pos_of_lt_pi (by linarith) g01).ne' hX hY
    · simp only [List.map_cons, WulffPolyAngles, WulffPolyGaps, wulffPolyLast] at hA
      obtain ⟨⟨⟨h01, g01⟩, ⟨h12, g12⟩, ⟨h23, g23⟩, ⟨h34, g34⟩, hrest⟩, s1, s2⟩ := hA
      have hlast := gaps_le_last (rest.map Prod.fst) a4 hrest
      by_cases c1 : a2 - a0 < π
      · obtain ⟨α, β, hcos, hsin, hcoef⟩ := dir_between (by linarith : a0 < a1) h12 c1
        refine lorentz_cut [] ((a3, x3, y3) :: (a4, x4, y4) :: rest) a0 a1 a2 x0 y0 x1 y1 x2 y2
          α β hcos hsin hcoef hW (fun hpos => ih _ (by simp only [List.length_cons, List.nil_append] at hlen ⊢; omega) ?_ ?_ ?_ hpos)
        · simp only [List.nil_append, List.map_cons, WulffPolyAngles, WulffPolyGaps,
            wulffPolyLast]
          exact ⟨⟨⟨by linarith, c1⟩, ⟨h23, g23⟩, ⟨h34, g34⟩, hrest⟩, s1, s2⟩
        · exact (xsum_cut [] _ a0 a1 a2 x0 y0 x1 y1 x2 y2 α β hcos hsin).symm.trans hX
        · exact (ysum_cut [] _ a0 a1 a2 x0 y0 x1 y1 x2 y2 α β hcos hsin).symm.trans hY
      by_cases c3 : a4 - a2 < π
      · obtain ⟨α, β, hcos, hsin, hcoef⟩ := dir_between h23 h34 c3
        refine lorentz_cut [(a0, x0, y0), (a1, x1, y1)] rest a2 a3 a4 x2 y2 x3 y3 x4 y4
          α β hcos hsin hcoef hW (fun hpos => ih _ (by simp only [List.length_cons, List.nil_append, List.cons_append] at hlen ⊢; omega) ?_ ?_ ?_ hpos)
        · simp only [List.cons_append, List.nil_append, List.map_cons, WulffPolyAngles,
            WulffPolyGaps, wulffPolyLast]
          exact ⟨⟨⟨h01, g01⟩, ⟨h12, g12⟩, ⟨by linarith, c3⟩, hrest⟩, s1, s2⟩
        · exact (xsum_cut [(a0, x0, y0), (a1, x1, y1)] rest a2 a3 a4 x2 y2 x3 y3 x4 y4 α β hcos
            hsin).symm.trans hX
        · exact (ysum_cut [(a0, x0, y0), (a1, x1, y1)] rest a2 a3 a4 x2 y2 x3 y3 x4 y4 α β hcos
            hsin).symm.trans hY
      exfalso
      linarith

/-- **Minkowski's mixed-area inequality for polygons with common edge directions.** For two closed
edge-length vectors `x`, `y` on admissible directions with `Q(y) > 0`, the forms
`Q(x) = ∑_{i<j} xᵢxⱼ(dᵢ×dⱼ)`, `Q(y)` and `B(x,y) = ∑_{i<j} xᵢyⱼ(dᵢ×dⱼ)` satisfy
`Q(x) Q(y) ≤ B(x,y)²`. No sign condition on the lengths is needed. -/
theorem wulff_polygon_minkowski (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hX : wulffPolyXSum T = 0)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyMixed (wulffPolyDiagY T)) :
    wulffPolyMixed (wulffPolyDiagX T) * wulffPolyMixed (wulffPolyDiagY T) ≤
      wulffPolyMixed T ^ 2 :=
  minkowski_aux T.length T le_rfl hA hX hY hW

/-! ### Area and energy -/

private theorem shoelace_cons (v e : ℝ × ℝ) (E : List (ℝ × ℝ)) :
    wulffPolyShoelace v (e :: E) = wulffPolyCross v (v + e) + wulffPolyShoelace (v + e) E := rfl

/-- Shoelace sum of a polygon with edge vectors `xᵢ dᵢ`, before using closure. -/
private theorem shoelace_eq (v : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) :
    wulffPolyShoelace v (wulffPolyEdgesX T) =
      wulffPolyCross v (wulffPolyXSum T) + wulffPolyMixed (wulffPolyDiagX T) := by
  induction T generalizing v with
  | nil => simp [wulffPolyShoelace, wulffPolyEdgesX, xsum_nil, wulffPolyCross, mixed_nil,
      wulffPolyDiagX]
  | cons t T ih =>
    have e : wulffPolyEdgesX (t :: T) = (t.2.1 • wulffPolyDir t.1) :: wulffPolyEdgesX T := rfl
    rw [e, shoelace_cons, ih, diagX_cons, mixed_cons, ysum_diagX, xsum_cons]
    simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    ring

/-- For a closed edge list the shoelace sum (twice the area) equals the diagonal form `Q(x)`. -/
theorem wulffPolyShoelace_eq_mixed (v : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hX : wulffPolyXSum T = 0) :
    wulffPolyShoelace v (wulffPolyEdgesX T) = wulffPolyMixed (wulffPolyDiagX T) := by
  rw [shoelace_eq, hX]
  simp [wulffPolyCross]

theorem edgesY_eq (T : List (ℝ × ℝ × ℝ)) :
    wulffPolyEdgesY T = wulffPolyEdgesX (wulffPolyDiagY T) := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    simp only [wulffPolyEdgesY, wulffPolyEdgesX, wulffPolyDiagY, List.map_cons] at ih ⊢
    rw [ih]

theorem diagX_diagY (T : List (ℝ × ℝ × ℝ)) :
    wulffPolyDiagX (wulffPolyDiagY T) = wulffPolyDiagY T := by
  induction T with
  | nil => rfl
  | cons t T ih => rw [diagY_cons, diagX_cons, ih]

private theorem energy_nil (w : ℝ × ℝ) : wulffPolyEnergy w [] = 0 := by
  simp [wulffPolyEnergy, wulffPolySupport]

private theorem energy_cons (w : ℝ × ℝ) (t : ℝ × ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) :
    wulffPolyEnergy w (t :: T) = wulffPolyCross w (wulffPolyDir t.1) * t.2.1 +
      wulffPolyEnergy (w + t.2.2 • wulffPolyDir t.1) T := by
  simp [wulffPolyEnergy, wulffPolySupport]

theorem energy_eq (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) :
    wulffPolyEnergy w T = wulffPolyCross w (wulffPolyXSum T) + wulffPolyMixed (wulffPolySwap T) := by
  induction T generalizing w with
  | nil => simp [energy_nil, xsum_nil, wulffPolyCross, mixed_nil, wulffPolySwap]
  | cons t T ih =>
    rw [energy_cons, ih, swap_cons, mixed_cons, ysum_swap, xsum_cons]
    simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    ring

/-- For closed `x` and `y` the crystalline energy `∑ γᵢ xᵢ` equals the mixed form
`B(x,y) = ∑_{i<j} xᵢyⱼ(dᵢ×dⱼ)`, twice the mixed area. -/
theorem wulffPolyEnergy_eq_mixed (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hX : wulffPolyXSum T = 0) (hY : wulffPolyYSum T = 0) :
    wulffPolyEnergy w T = wulffPolyMixed T := by
  have h := mixed_sub_swap T
  rw [hX, hY] at h
  rw [energy_eq, hX]
  simp only [wulffPolyCross, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero] at h ⊢
  linarith

/-- **Wulff inequality for polygons.** With `2A(P)` and `2A(W)` the shoelace sums of the competitor
and of the Wulff polygon, `(2A(P)) (2A(W)) ≤ E²`, i.e. `E² ≥ 4 A(P) A(W)`. -/
theorem wulff_polygon_energy_sq (v v' w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hX : wulffPolyXSum T = 0)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace v' (wulffPolyEdgesY T)) :
    wulffPolyShoelace v (wulffPolyEdgesX T) * wulffPolyShoelace v' (wulffPolyEdgesY T) ≤
      wulffPolyEnergy w T ^ 2 := by
  have hYd : wulffPolyXSum (wulffPolyDiagY T) = 0 := (xsum_diagY T).trans hY
  rw [edgesY_eq, wulffPolyShoelace_eq_mixed v' _ hYd, diagX_diagY] at hW ⊢
  rw [wulffPolyShoelace_eq_mixed v T hX, wulffPolyEnergy_eq_mixed w T hX hY]
  exact wulff_polygon_minkowski T hA hX hY hW

private theorem energy_nonneg (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hx : ∀ t ∈ T, 0 ≤ t.2.1) (hγ : ∀ g ∈ wulffPolySupport w T, 0 ≤ g) :
    0 ≤ wulffPolyEnergy w T := by
  induction T generalizing w with
  | nil => simp [energy_nil]
  | cons t T ih =>
    rw [energy_cons]
    have h1 : 0 ≤ wulffPolyCross w (wulffPolyDir t.1) := hγ _ (by simp [wulffPolySupport])
    have h2 : 0 ≤ t.2.1 := hx t (by simp)
    have h3 := ih (w + t.2.2 • wulffPolyDir t.1) (fun s hs => hx s (by simp [hs]))
      (fun g hg => hγ g (by simp [wulffPolySupport, hg]))
    exact add_nonneg (mul_nonneg h1 h2) h3

/-- **Wulff minimality among convex polygons of equal area.** If the competitor has nonnegative
edge lengths, the support numbers of `W` are nonnegative and both polygons have the same area,
then the energy of `W` with its own support numbers does not exceed the competitor's energy. -/
theorem wulff_polygon_minimizes (v v' w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hX : wulffPolyXSum T = 0)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace v' (wulffPolyEdgesY T))
    (hArea : wulffPolyShoelace v (wulffPolyEdgesX T) = wulffPolyShoelace v' (wulffPolyEdgesY T))
    (hx : ∀ t ∈ T, 0 ≤ t.2.1) (hγ : ∀ g ∈ wulffPolySupport w T, 0 ≤ g) :
    wulffPolyEnergy w (wulffPolyDiagY T) ≤ wulffPolyEnergy w T := by
  have hsq := wulff_polygon_energy_sq v v' w T hA hX hY hW
  have hE := energy_nonneg w T hx hγ
  have hYd : wulffPolyXSum (wulffPolyDiagY T) = 0 := (xsum_diagY T).trans hY
  have hEW : wulffPolyEnergy w (wulffPolyDiagY T) = wulffPolyShoelace v' (wulffPolyEdgesY T) := by
    rw [energy_eq, hYd, swap_diagY, edgesY_eq, wulffPolyShoelace_eq_mixed v' _ hYd, diagX_diagY]
    simp [wulffPolyCross]
  rw [hEW]
  rw [hArea] at hsq
  nlinarith

end Coelestis.Surface
