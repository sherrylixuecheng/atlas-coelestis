import Coelestis.Surface.WulffCurveBoundary
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Basis.Fin

/-!
# SF-09 · Equality case for curves: tangent statement and facet lengths

**Theory.** Planar crystalline Wulff construction (rounds 1–27). `W` is the convex Wulff polygon
(vertex hull of an admissible closed facet polygon `T` with first vertex `w`, positive area
`|W| = Q(y)/2`, positive support numbers, so `0 ∈ interior W`). Facet `i` has direction
`dᵢ = (cos φᵢ, sin φᵢ)`, length `yᵢ` and start vertex `wᵢ = w + ∑_{k<i} yₖdₖ`. For a closed curve
`γ` with absolutely continuous coordinates on `[0,1]`, `E_W(γ) = ∫₀¹ h_W(γ')`, `2A(γ) = ∫₀¹ γ × γ'`
and `λ = E_W(γ)/(2|W|)`. Round 27 (SF-09.18) proved: if `E_W(γ)² ≤ 2A(γ)·2|W|` (equality in the
Wulff inequality) and `2A(γ) > 0`, the convex hull of the curve is `c + λW` and the curve lies on
`c + λ∂W`.

**Results.**
* `wulff_curve_equality_support`: in the equality case, at almost every time the
  tangent line supports `c + λW` at `γ(τ)`, with `c + λW` on its left:
  `p × γ'(τ) ≤ γ(τ) × γ'(τ)` for all `p ∈ c + λW`. Path: `γ(τ) = c + λq(τ)`, `q(τ) ∈ W`, so
  `(γ − c) × γ' ≤ λ h_W(γ')` everywhere; the integrals agree (`∫ c × γ' = 0`, `2A = λE`), so equality
  holds a.e. (`wct_support_ae`).
* `wulff_curve_equality_tangent`, the tangent statement: with the same `c` and `λ`,
  (i) at a.e. time at which the curve is in the relative interior of facet `i` of `c + λW`
  (`yᵢ > 0`), `γ' = r dᵢ` with `r ≥ 0`; (ii) at a.e. time at which the curve is at a vertex,
  `γ' = 0`; (iii) for every facet, `∫ 1[γ(τ) ∈ relint facet i] ⟨γ'(τ), dᵢ⟩ dτ = λ yᵢ`: each facet is
  traversed exactly once in total, forward, with length `λ` times the edge length of `W`.
  Path: (i) from the support identity, testing `p` = the two end points of the facet and `p = 0`;
  (ii) the derivative vanishes a.e. on a level set (isolated points are countable,
  `deriv_zero_of_frequently_const`); (iii) upper bound `ℓᵢ ≤ λyᵢ` by pushing facet `i` of `W` in by
  `ε` (`Wε = W ∩ {p × dᵢ ≤ γᵢ − ε}`): SF-09.17 for `Wε` gives
  `(E − εℓᵢ)² ≥ E_{Wε}(γ)² ≥ 2A·2|Wε|` and the cut-off cap has area `≤ ε(yᵢ + 2Cε)` (the neighbouring
  facets bound it laterally, `wct_lateral`, `wct_cap`); letting `ε → 0` gives `Eℓᵢ ≤ 2A yᵢ`
  (`wct_perturb`). Lower bound: the curve lies on `∂(c + λW)`, every frontier point of `W` is a
  vertex or in the relative interior of a facet (`wct_frontier`), so `E ≤ ∑ γᵢℓᵢ ≤ λ∑γᵢyᵢ = E` and
  every inequality is an equality.
* `wulff_curve_equality_tangent_lipschitz`: the same for Lipschitz (in particular
  piecewise C¹) closed curves.

The test file records a counterexample to the boundary rate `O(D)` (round 28 target 2): rectangles
`2(1 + a) × 2(1 − a)` against the square have `D = 64a²` and a vertex at distance `≥ a` from every
translate of `λW`, so `wulff_general_walk_boundary_stable`'s `√D` cannot be replaced by `D`.

**Assumptions.** As SF-09.18: admissible `T`, `y ≥ 0`, positive area, positive support numbers;
`2A(γ) > 0` and `E_W(γ)² ≤ 2A(γ)·2|W|`.

**Not covered.** A monotone reparametrization (the statement is in terms of the a.e. derivative,
facet times and speeds, not of a homeomorphism onto `∂(c + λW)`); the rate of the boundary form
other than `√D` (`O(D)` is false, see the test; whether `O(D)` holds for the distance to the boundary
of the curve's own convex hull is open here); BV parametrizations; non-polygonal `W`; dimension
three.

Statement file: `CoelestisStatements/Surface/WulffCurveTangent.lean`.

Catalogue: SF-09.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

open Set MeasureTheory Filter Topology Pointwise

/-! ### Part A: facets of the Wulff polygon -/

/-- Terms `f(wᵢ, tᵢ)` along the facet list, `wᵢ = w + ∑_{k<i} yₖdₖ` the start vertex of facet `i`. -/
noncomputable def wctTerms (f : ℝ × ℝ → ℝ × ℝ × ℝ → ℝ) : ℝ × ℝ → List (ℝ × ℝ × ℝ) → List ℝ
  | _, [] => []
  | w, t :: T => f w t :: wctTerms f (w + t.2.2 • wulffPolyDir t.1) T

/-- Points strictly inside every facet half-plane. -/
def wctStrict (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p | ∀ (P Q : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ), T = P ++ t :: Q →
    wulffPolyCross p (wulffPolyDir t.1) < wulffPolyCross (w + wulffPolyYSum P) (wulffPolyDir t.1)}

theorem wct_ysum_cons (t : ℝ × ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) :
    wulffPolyYSum (t :: T) = t.2.2 • wulffPolyDir t.1 + wulffPolyYSum T := by
  simp [wulffPolyYSum]

theorem wct_ysum_append (L₁ L₂ : List (ℝ × ℝ × ℝ)) :
    wulffPolyYSum (L₁ ++ L₂) = wulffPolyYSum L₁ + wulffPolyYSum L₂ := by
  simp [wulffPolyYSum]

theorem wct_ysum_single (t : ℝ × ℝ × ℝ) : wulffPolyYSum [t] = t.2.2 • wulffPolyDir t.1 := by
  simp [wulffPolyYSum]

theorem wct_terms_mem (f : ℝ × ℝ → ℝ × ℝ × ℝ → ℝ) :
    ∀ (P : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ) (Q : List (ℝ × ℝ × ℝ)) (w : ℝ × ℝ),
      f (w + wulffPolyYSum P) t ∈ wctTerms f w (P ++ t :: Q)
  | [], t, Q, w => by simp [wctTerms, wulffPolyYSum]
  | s :: P, t, Q, w => by
    have h := wct_terms_mem f P t Q (w + s.2.2 • wulffPolyDir s.1)
    rw [wct_ysum_cons, ← add_assoc]
    simp only [List.cons_append, wctTerms]
    exact List.mem_cons_of_mem _ h

theorem wct_terms_decomp (f : ℝ × ℝ → ℝ × ℝ × ℝ → ℝ) :
    ∀ (T : List (ℝ × ℝ × ℝ)) (w : ℝ × ℝ) (x : ℝ), x ∈ wctTerms f w T →
      ∃ (P : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ) (Q : List (ℝ × ℝ × ℝ)),
        T = P ++ t :: Q ∧ x = f (w + wulffPolyYSum P) t
  | [], w, x, hx => by simp [wctTerms] at hx
  | t :: T, w, x, hx => by
    simp only [wctTerms, List.mem_cons] at hx
    rcases hx with hx | hx
    · exact ⟨[], t, T, rfl, by simp [wulffPolyYSum, hx]⟩
    · obtain ⟨P, t', Q, hT, hxe⟩ := wct_terms_decomp f T _ x hx
      refine ⟨t :: P, t', Q, by rw [hT]; rfl, ?_⟩
      rw [hxe, wct_ysum_cons, add_assoc]

theorem wct_terms_congr (f g : ℝ × ℝ → ℝ × ℝ × ℝ → ℝ) :
    ∀ (T : List (ℝ × ℝ × ℝ)) (w : ℝ × ℝ),
      (∀ (P : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ) (Q : List (ℝ × ℝ × ℝ)), T = P ++ t :: Q →
        f (w + wulffPolyYSum P) t = g (w + wulffPolyYSum P) t) →
      wctTerms f w T = wctTerms g w T
  | [], _, _ => rfl
  | t :: T, w, h => by
    have h0 := h [] t T rfl
    simp only [wulffPolyYSum, List.map_nil, List.sum_nil, add_zero] at h0
    have ih := wct_terms_congr f g T (w + t.2.2 • wulffPolyDir t.1) (fun P t' Q hT => by
      have := h (t :: P) t' Q (by rw [hT]; rfl)
      rwa [wct_ysum_cons, ← add_assoc] at this)
    simp only [wctTerms, h0, ih]

theorem wct_terms_sub (f g : ℝ × ℝ → ℝ × ℝ × ℝ → ℝ) :
    ∀ (T : List (ℝ × ℝ × ℝ)) (w : ℝ × ℝ),
      (wctTerms (fun a t => f a t - g a t) w T).sum =
        (wctTerms f w T).sum - (wctTerms g w T).sum
  | [], _ => by simp [wctTerms]
  | t :: T, w => by
    simp only [wctTerms, List.sum_cons]
    rw [wct_terms_sub f g T]
    ring

theorem wct_terms_mul (k : ℝ) (f : ℝ × ℝ → ℝ × ℝ × ℝ → ℝ) :
    ∀ (T : List (ℝ × ℝ × ℝ)) (w : ℝ × ℝ),
      (wctTerms (fun a t => k * f a t) w T).sum = k * (wctTerms f w T).sum
  | [], _ => by simp [wctTerms]
  | t :: T, w => by
    simp only [wctTerms, List.sum_cons]
    rw [wct_terms_mul k f T]
    ring

theorem wct_terms_integral (F : ℝ × ℝ → ℝ × ℝ × ℝ → ℝ → ℝ) :
    ∀ (T : List (ℝ × ℝ × ℝ)) (w : ℝ × ℝ),
      (∀ (P : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ) (Q : List (ℝ × ℝ × ℝ)), T = P ++ t :: Q →
        IntervalIntegrable (F (w + wulffPolyYSum P) t) volume 0 1) →
      IntervalIntegrable (fun τ => (wctTerms (fun a t => F a t τ) w T).sum) volume 0 1 ∧
        ∫ τ in (0 : ℝ)..1, (wctTerms (fun a t => F a t τ) w T).sum =
          (wctTerms (fun a t => ∫ τ in (0 : ℝ)..1, F a t τ) w T).sum
  | [], _, _ => by
    simp only [wctTerms, List.sum_nil]
    exact ⟨intervalIntegrable_const, by simp⟩
  | t :: T, w, hF => by
    have h0 := hF [] t T rfl
    simp only [wulffPolyYSum, List.map_nil, List.sum_nil, add_zero] at h0
    have ih := wct_terms_integral F T (w + t.2.2 • wulffPolyDir t.1) (fun P t' Q hT => by
      have := hF (t :: P) t' Q (by rw [hT]; rfl)
      rwa [wct_ysum_cons, ← add_assoc] at this)
    simp only [wctTerms, List.sum_cons]
    exact ⟨h0.add ih.1, by rw [intervalIntegral.integral_add h0 ih.1, ih.2]⟩

/-- `∑ γᵢ yᵢ` over the facets is the energy of `W` with its own lengths. -/
theorem wct_terms_energyY :
    ∀ (T : List (ℝ × ℝ × ℝ)) (w : ℝ × ℝ),
      (wctTerms (fun a t => wulffPolyCross a (wulffPolyDir t.1) * t.2.2) w T).sum =
        wulffPolyEnergy w (wulffPolyDiagY T)
  | [], w => by simp [wctTerms, wulffPolyEnergy, wulffPolyDiagY, wulffPolySupport]
  | t :: T, w => by
    have ih := wct_terms_energyY T (w + t.2.2 • wulffPolyDir t.1)
    simp only [wctTerms, List.sum_cons, ih]
    simp only [wulffPolyEnergy, wulffPolyDiagY, List.map_cons, wulffPolySupport,
      List.zipWith_cons_cons, List.sum_cons]

/-- `2|W| = ∑ γᵢ yᵢ` (twice the area of the closed Wulff polygon). -/
theorem wct_shoelace_terms (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (hY : wulffPolyYSum T = 0) :
    wulffPolyShoelace w (wulffPolyEdgesY T) =
      (wctTerms (fun a t => wulffPolyCross a (wulffPolyDir t.1) * t.2.2) w T).sum := by
  rw [wct_terms_energyY, whq_shoelace_Y w T hY]
  have hX : wulffPolyXSum (wulffPolyDiagY T) = 0 := by
    rw [← hY]; simp [wulffPolyXSum, wulffPolyYSum, wulffPolyDiagY, List.map_map, Function.comp_def]
  have hY' : wulffPolyYSum (wulffPolyDiagY T) = 0 := by
    rw [← hY]; simp [wulffPolyYSum, wulffPolyDiagY, List.map_map, Function.comp_def]
  exact (wulffPolyEnergy_eq_mixed w (wulffPolyDiagY T) hX hY').symm

theorem wct_head_mem (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) : w ∈ wulffPolyVerts w T := by
  cases T <;> simp [wulffPolyVerts]

/-- The two end points of facet `t` are vertices. -/
theorem wct_vert_mem :
    ∀ (P : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ) (Q : List (ℝ × ℝ × ℝ)) (w : ℝ × ℝ),
      w + wulffPolyYSum P ∈ wulffPolyVerts w (P ++ t :: Q) ∧
        w + wulffPolyYSum P + t.2.2 • wulffPolyDir t.1 ∈ wulffPolyVerts w (P ++ t :: Q)
  | [], t, Q, w => by
    simp only [List.nil_append, wulffPolyVerts, wulffPolyYSum, List.map_nil, List.sum_nil,
      add_zero]
    exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ (wct_head_mem _ _)⟩
  | s :: P, t, Q, w => by
    obtain ⟨h1, h2⟩ := wct_vert_mem P t Q (w + s.2.2 • wulffPolyDir s.1)
    rw [wct_ysum_cons, ← add_assoc]
    simp only [List.cons_append, wulffPolyVerts]
    exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

theorem wct_gaps_tail : ∀ (a : ℝ) (l : List ℝ), WulffPolyGaps (a :: l) → WulffPolyGaps l
  | _, [], _ => trivial
  | _, _ :: _, h => h.2

theorem wct_gaps_mid : ∀ (l₁ : List ℝ) (a b : ℝ) (l₂ : List ℝ),
    WulffPolyGaps (l₁ ++ a :: b :: l₂) → a < b ∧ b - a < π
  | [], _, _, _, h => h.1
  | x :: l₁, a, b, l₂, h => wct_gaps_mid l₁ a b l₂ (wct_gaps_tail x _ h)

theorem wct_last_append : ∀ (a : ℝ) (l : List ℝ) (b : ℝ), wulffPolyLast a (l ++ [b]) = b
  | _, [], _ => rfl
  | _, x :: l, b => wct_last_append x l b

theorem wct_gaps_of_angles : ∀ l : List ℝ, WulffPolyAngles l → WulffPolyGaps l
  | [], h => h.elim
  | _ :: _, h => h.1

theorem wct_cross_dir (α β : ℝ) :
    wulffPolyCross (wulffPolyDir α) (wulffPolyDir β) = Real.sin (β - α) := by
  simp only [wulffPolyCross, wulffPolyDir, Real.sin_sub]
  ring

/-- `u × d(φ') = ⟨u, d(φ)⟩ sin(φ' − φ) + (u × d(φ)) cos(φ' − φ)`. -/
theorem wct_cross_decomp (u : ℝ × ℝ) (φ φ' : ℝ) :
    wulffPolyCross u (wulffPolyDir φ') =
      (u.1 * Real.cos φ + u.2 * Real.sin φ) * Real.sin (φ' - φ) +
        wulffPolyCross u (wulffPolyDir φ) * Real.cos (φ' - φ) := by
  simp only [wulffPolyCross, wulffPolyDir, Real.sin_sub, Real.cos_sub]
  linear_combination (-(u.1 * Real.sin φ' - u.2 * Real.cos φ')) * Real.sin_sq_add_cos_sq φ

/-- A vector with `u × d(φ) = 0` is `⟨u, d(φ)⟩ d(φ)`. -/
theorem wct_parallel (u : ℝ × ℝ) (φ : ℝ) (h : wulffPolyCross u (wulffPolyDir φ) = 0) :
    u = (u.1 * Real.cos φ + u.2 * Real.sin φ) • wulffPolyDir φ := by
  simp only [wulffPolyCross, wulffPolyDir] at h
  ext
  · simp only [wulffPolyDir, Prod.smul_fst, smul_eq_mul]
    linear_combination Real.sin φ * h - u.1 * Real.sin_sq_add_cos_sq φ
  · simp only [wulffPolyDir, Prod.smul_snd, smul_eq_mul]
    linear_combination (-Real.cos φ) * h - u.2 * Real.sin_sq_add_cos_sq φ

theorem wct_dot_dir (r φ : ℝ) :
    (r • wulffPolyDir φ).1 * Real.cos φ + (r • wulffPolyDir φ).2 * Real.sin φ = r := by
  simp only [wulffPolyDir, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination r * Real.sin_sq_add_cos_sq φ

theorem wct_cross_smul_left (k : ℝ) (p u : ℝ × ℝ) :
    wulffPolyCross (k • p) u = k * wulffPolyCross p u := by
  simp only [wulffPolyCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem wct_cross_smul_right (k : ℝ) (p u : ℝ × ℝ) :
    wulffPolyCross p (k • u) = k * wulffPolyCross p u := by
  simp only [wulffPolyCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem wct_cross_add_left (p q u : ℝ × ℝ) :
    wulffPolyCross (p + q) u = wulffPolyCross p u + wulffPolyCross q u := by
  simp only [wulffPolyCross, Prod.fst_add, Prod.snd_add]; ring

theorem wct_cross_sub_left (p q u : ℝ × ℝ) :
    wulffPolyCross (p - q) u = wulffPolyCross p u - wulffPolyCross q u := by
  simp only [wulffPolyCross, Prod.fst_sub, Prod.snd_sub]; ring

theorem wct_cross_self (φ : ℝ) : wulffPolyCross (wulffPolyDir φ) (wulffPolyDir φ) = 0 := by
  simp only [wulffPolyCross]; ring

/-- The facet following `t` (cyclically): its start vertex is the end vertex of `t`. -/
theorem wct_next (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (hA : WulffPolyAngles (T.map Prod.fst))
    (hY : wulffPolyYSum T = 0) (P : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ) (Q : List (ℝ × ℝ × ℝ))
    (hT : T = P ++ t :: Q) :
    ∃ (P' : List (ℝ × ℝ × ℝ)) (t' : ℝ × ℝ × ℝ) (Q' : List (ℝ × ℝ × ℝ)),
      T = P' ++ t' :: Q' ∧
        w + wulffPolyYSum P' = w + wulffPolyYSum P + t.2.2 • wulffPolyDir t.1 ∧
        0 < Real.sin (t'.1 - t.1) := by
  rcases Q with _ | ⟨t', Q⟩
  · rcases P with _ | ⟨t₀, P₀⟩
    · subst hT
      have h1 : π < wulffPolyLast t.1 [] - t.1 := hA.2.1
      simp only [wulffPolyLast, sub_self] at h1
      linarith [Real.pi_pos]
    · refine ⟨[], t₀, P₀ ++ [t], by rw [hT]; simp, ?_, ?_⟩
      · have e : wulffPolyYSum (t₀ :: P₀) + t.2.2 • wulffPolyDir t.1 = 0 := by
          rw [← hY, hT, wct_ysum_append, wct_ysum_single]
        rw [add_assoc, e]
        simp [wulffPolyYSum]
      · have hA' : WulffPolyAngles (t₀.1 :: (P₀.map Prod.fst ++ [t.1])) := by
          rw [hT] at hA; simpa using hA
        obtain ⟨-, h1, h2⟩ := hA'
        rw [wct_last_append] at h1 h2
        rw [← Real.sin_add_two_pi]
        apply Real.sin_pos_of_pos_of_lt_pi <;> linarith
  · refine ⟨P ++ [t], t', Q, by rw [hT]; simp, ?_, ?_⟩
    · rw [wct_ysum_append, wct_ysum_single, add_assoc]
    · have hg : WulffPolyGaps (P.map Prod.fst ++ t.1 :: t'.1 :: Q.map Prod.fst) := by
        have := wct_gaps_of_angles _ hA
        rw [hT] at this; simpa using this
      obtain ⟨g1, g2⟩ := wct_gaps_mid _ _ _ _ hg
      apply Real.sin_pos_of_pos_of_lt_pi <;> linarith

/-- The facet preceding `t` (cyclically): its end vertex is the start vertex of `t`. -/
theorem wct_prev (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ)) (hA : WulffPolyAngles (T.map Prod.fst))
    (hY : wulffPolyYSum T = 0) (P : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ) (Q : List (ℝ × ℝ × ℝ))
    (hT : T = P ++ t :: Q) :
    ∃ (P'' : List (ℝ × ℝ × ℝ)) (t'' : ℝ × ℝ × ℝ) (Q'' : List (ℝ × ℝ × ℝ)),
      T = P'' ++ t'' :: Q'' ∧
        w + wulffPolyYSum P'' + t''.2.2 • wulffPolyDir t''.1 = w + wulffPolyYSum P ∧
        0 < Real.sin (t.1 - t''.1) := by
  rcases List.eq_nil_or_concat' P with hP | ⟨L, b, hP⟩
  · subst hP
    rcases List.eq_nil_or_concat' Q with hQ | ⟨L, b, hQ⟩
    · subst hQ; subst hT
      have h1 : π < wulffPolyLast t.1 [] - t.1 := hA.2.1
      simp only [wulffPolyLast, sub_self] at h1
      linarith [Real.pi_pos]
    · subst hQ
      refine ⟨t :: L, b, [], by rw [hT]; simp, ?_, ?_⟩
      · have e : wulffPolyYSum (t :: L) + b.2.2 • wulffPolyDir b.1 = 0 := by
          rw [← hY, hT, ← wct_ysum_single, ← wct_ysum_append]; simp
        rw [add_assoc, e]
        simp [wulffPolyYSum]
      · have hA' : WulffPolyAngles (t.1 :: (L.map Prod.fst ++ [b.1])) := by
          rw [hT] at hA; simpa using hA
        obtain ⟨-, h1, h2⟩ := hA'
        rw [wct_last_append] at h1 h2
        rw [← Real.sin_add_two_pi]
        apply Real.sin_pos_of_pos_of_lt_pi <;> linarith
  · subst hP
    refine ⟨L, b, t :: Q, by rw [hT]; simp, ?_, ?_⟩
    · rw [wct_ysum_append, wct_ysum_single, add_assoc]
    · have hg : WulffPolyGaps (L.map Prod.fst ++ b.1 :: t.1 :: Q.map Prod.fst) := by
        have := wct_gaps_of_angles _ hA
        rw [hT] at this; simpa using this
      obtain ⟨g1, g2⟩ := wct_gaps_mid _ _ _ _ hg
      apply Real.sin_pos_of_pos_of_lt_pi <;> linarith

/-- Every point of `W` lies in every facet half-plane. -/
theorem wct_halfplane (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (P : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ) (Q : List (ℝ × ℝ × ℝ))
    (hT : T = P ++ t :: Q) (p : ℝ × ℝ) (hp : p ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w T}) :
    wulffPolyCross p (wulffPolyDir t.1) ≤
      wulffPolyCross (w + wulffPolyYSum P) (wulffPolyDir t.1) := by
  rw [← wulff_halfplanes_eq_convexHull w T hA hy hY] at hp
  exact hp P Q t hT

/-- The support numbers of the facets are positive. -/
theorem wct_supp_pos (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hγ : ∀ t ∈ T, 0 < wulffSupportFn w T t.1)
    (P : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ) (Q : List (ℝ × ℝ × ℝ)) (hT : T = P ++ t :: Q) :
    0 < wulffPolyCross (w + wulffPolyYSum P) (wulffPolyDir t.1) := by
  obtain ⟨⟨p, hp, hpe⟩, -⟩ := wulff_support_fn_isGreatest w T hA hy hY t.1
  have ht : t ∈ T := by rw [hT]; simp
  have h1 := hp P Q t hT
  simp only at hpe
  rw [hpe] at h1
  linarith [hγ t ht]

theorem wct_strict_open : ∀ (T : List (ℝ × ℝ × ℝ)) (w : ℝ × ℝ), IsOpen (wctStrict w T)
  | [], w => by
    convert isOpen_univ
    ext p
    simp only [wctStrict, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    intro P Q t h
    exact absurd h.symm (by simp)
  | t :: T, w => by
    have e : wctStrict w (t :: T) =
        {p | wulffPolyCross p (wulffPolyDir t.1) < wulffPolyCross w (wulffPolyDir t.1)} ∩
          wctStrict (w + t.2.2 • wulffPolyDir t.1) T := by
      ext p
      simp only [wctStrict, Set.mem_setOf_eq, Set.mem_inter_iff]
      constructor
      · intro h
        refine ⟨by simpa [wulffPolyYSum] using h [] T t rfl, fun P Q t' hT => ?_⟩
        have := h (t :: P) Q t' (by rw [hT]; rfl)
        rwa [wct_ysum_cons, ← add_assoc] at this
      · rintro ⟨h1, h2⟩ P Q t' hT
        rcases P with _ | ⟨s, P⟩
        · simp only [List.nil_append, List.cons.injEq] at hT
          obtain ⟨rfl, rfl⟩ := hT
          simpa [wulffPolyYSum] using h1
        · simp only [List.cons_append, List.cons.injEq] at hT
          obtain ⟨rfl, hT⟩ := hT
          have := h2 P Q t' hT
          rwa [wct_ysum_cons, ← add_assoc]
    rw [e]
    refine IsOpen.inter ?_ (wct_strict_open T _)
    exact isOpen_lt (by unfold wulffPolyCross; fun_prop) continuous_const

theorem wct_strict_sub (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) : wctStrict w T ⊆ convexHull ℝ {u | u ∈ wulffPolyVerts w T} := by
  intro p hp
  rw [← wulff_halfplanes_eq_convexHull w T hA hy hY]
  exact fun P Q t hT => (hp P Q t hT).le

theorem wct_zero_interior (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hγ : ∀ t ∈ T, 0 < wulffSupportFn w T t.1) :
    (0 : ℝ × ℝ) ∈ interior (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) := by
  refine interior_maximal (wct_strict_sub w T hA hy hY) (wct_strict_open T w) ?_
  intro P Q t hT
  have := wct_supp_pos w T hA hy hY hγ P t Q hT
  simpa [wulffPolyCross] using this

/-- Lateral bound, algebraic core: with the half-planes of the facet (direction `φ`, start `a`,
length `y`) and of its two neighbours (directions `φ'`, `φ''`, with `sin(φ' − φ) > 0`,
`sin(φ − φ'') > 0`, through the end and start points), a point at depth `κ` projects onto the facet
line within `Cκ` of the facet. -/
theorem wct_lateral_core (a p : ℝ × ℝ) (φ φ' φ'' y : ℝ) (hsP : 0 < Real.sin (φ' - φ))
    (hsM : 0 < Real.sin (φ - φ''))
    (hκ : wulffPolyCross p (wulffPolyDir φ) ≤ wulffPolyCross a (wulffPolyDir φ))
    (hnext : wulffPolyCross p (wulffPolyDir φ') ≤
      wulffPolyCross (a + y • wulffPolyDir φ) (wulffPolyDir φ'))
    (hprev : wulffPolyCross p (wulffPolyDir φ'') ≤ wulffPolyCross a (wulffPolyDir φ'')) :
    -((1 / Real.sin (φ' - φ) + 1 / Real.sin (φ - φ'')) *
        (wulffPolyCross a (wulffPolyDir φ) - wulffPolyCross p (wulffPolyDir φ))) ≤
      (p - a).1 * Real.cos φ + (p - a).2 * Real.sin φ ∧
    (p - a).1 * Real.cos φ + (p - a).2 * Real.sin φ ≤
      y + (1 / Real.sin (φ' - φ) + 1 / Real.sin (φ - φ'')) *
        (wulffPolyCross a (wulffPolyDir φ) - wulffPolyCross p (wulffPolyDir φ)) := by
  have e1 := wct_cross_sub_left p a (wulffPolyDir φ'')
  have e2 := wct_cross_decomp (p - a) φ φ''
  have e3 := wct_cross_sub_left p a (wulffPolyDir φ)
  have e4 : Real.sin (φ'' - φ) = -Real.sin (φ - φ'') := by rw [← Real.sin_neg, neg_sub]
  have e5 := wct_cross_decomp (p - (a + y • wulffPolyDir φ)) φ φ'
  have e6 := wct_cross_sub_left p (a + y • wulffPolyDir φ) (wulffPolyDir φ')
  have e7 : wulffPolyCross (p - (a + y • wulffPolyDir φ)) (wulffPolyDir φ) =
      wulffPolyCross p (wulffPolyDir φ) - wulffPolyCross a (wulffPolyDir φ) := by
    rw [wct_cross_sub_left, wct_cross_add_left, wct_cross_smul_left, wct_cross_self]; ring
  have e8 : (p - (a + y • wulffPolyDir φ)).1 * Real.cos φ +
      (p - (a + y • wulffPolyDir φ)).2 * Real.sin φ =
        (p - a).1 * Real.cos φ + (p - a).2 * Real.sin φ - y := by
    have := wct_dot_dir y φ
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at this ⊢
    linarith
  have c1 := Real.cos_le_one (φ'' - φ)
  have c2 := Real.cos_le_one (φ' - φ)
  rw [e4, e3] at e2
  rw [e8, e7] at e5
  set σ := (p - a).1 * Real.cos φ + (p - a).2 * Real.sin φ
  set κ := wulffPolyCross a (wulffPolyDir φ) - wulffPolyCross p (wulffPolyDir φ) with hκdef
  set sP := Real.sin (φ' - φ)
  set sM := Real.sin (φ - φ'')
  have hκ0 : 0 ≤ κ := by rw [hκdef]; linarith
  have hlo : -κ ≤ σ * sM := by
    have := mul_nonneg hκ0 (sub_nonneg.2 c1)
    nlinarith
  have hhi : (σ - y) * sP ≤ κ := by
    have := mul_nonneg hκ0 (sub_nonneg.2 c2)
    nlinarith
  have hC : (1 / sP + 1 / sM) * κ = κ / sP + κ / sM := by ring
  have hP : 0 ≤ κ / sP := div_nonneg hκ0 hsP.le
  have hM : 0 ≤ κ / sM := div_nonneg hκ0 hsM.le
  have hlo' : -κ / sM ≤ σ := by rwa [div_le_iff₀ hsM]
  have hhi' : σ - y ≤ κ / sP := by rwa [le_div_iff₀ hsP]
  rw [neg_div] at hlo'
  rw [hC]
  constructor <;> linarith

/-- Lateral bound near a facet: a point of `W` at depth `κ = γ − p × d` below the facet line
projects onto the facet line within `C κ` of the facet. -/
theorem wct_lateral (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (P : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ) (Q : List (ℝ × ℝ × ℝ))
    (hT : T = P ++ t :: Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w T},
      -(C * (wulffPolyCross (w + wulffPolyYSum P) (wulffPolyDir t.1) -
          wulffPolyCross p (wulffPolyDir t.1))) ≤
        (p - (w + wulffPolyYSum P)).1 * Real.cos t.1 +
          (p - (w + wulffPolyYSum P)).2 * Real.sin t.1 ∧
      (p - (w + wulffPolyYSum P)).1 * Real.cos t.1 +
          (p - (w + wulffPolyYSum P)).2 * Real.sin t.1 ≤
        t.2.2 + C * (wulffPolyCross (w + wulffPolyYSum P) (wulffPolyDir t.1) -
          wulffPolyCross p (wulffPolyDir t.1)) := by
  obtain ⟨P', t', Q', hT', hb, hsP⟩ := wct_next w T hA hY P t Q hT
  obtain ⟨P'', t'', Q'', hT'', ha, hsM⟩ := wct_prev w T hA hY P t Q hT
  refine ⟨1 / Real.sin (t'.1 - t.1) + 1 / Real.sin (t.1 - t''.1), by positivity, fun p hp => ?_⟩
  apply wct_lateral_core _ p t.1 t'.1 t''.1 t.2.2 hsP hsM
    (wct_halfplane w T hA hy hY P t Q hT p hp)
  · rw [← hb]; exact wct_halfplane w T hA hy hY P' t' Q' hT' p hp
  · rw [← ha, wct_cross_add_left, wct_cross_smul_left, wct_cross_self, mul_zero, add_zero]
    exact wct_halfplane w T hA hy hY P'' t'' Q'' hT'' p hp

/-- Points of the frontier of `W` are vertices or lie in the relative interior of a facet. -/
theorem wct_frontier (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (q : ℝ × ℝ)
    (hq : q ∈ frontier (convexHull ℝ {u | u ∈ wulffPolyVerts w T})) :
    q ∈ wulffPolyVerts w T ∨
      ∃ (P : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ) (Q : List (ℝ × ℝ × ℝ)),
        T = P ++ t :: Q ∧ 0 < t.2.2 ∧ ∃ s ∈ Ioo (0 : ℝ) 1,
          q = w + wulffPolyYSum P + (s * t.2.2) • wulffPolyDir t.1 := by
  have hclosed : IsClosed (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) :=
    ((wulffPolyVerts w T).finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hqW : q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w T} := by
    have := frontier_subset_closure hq
    rwa [hclosed.closure_eq] at this
  have hqs : q ∉ wctStrict w T := fun h =>
    hq.2 (interior_maximal (wct_strict_sub w T hA hy hY) (wct_strict_open T w) h)
  simp only [wctStrict, Set.mem_setOf_eq, not_forall, not_lt] at hqs
  obtain ⟨P, Q, t, hT, hge⟩ := hqs
  have hle := wct_halfplane w T hA hy hY P t Q hT q hqW
  obtain ⟨C, -, hC⟩ := wct_lateral w T hA hy hY P t Q hT
  obtain ⟨hlo, hhi⟩ := hC q hqW
  have hκ : wulffPolyCross (w + wulffPolyYSum P) (wulffPolyDir t.1) -
      wulffPolyCross q (wulffPolyDir t.1) = 0 := by linarith
  rw [hκ, mul_zero, neg_zero] at hlo
  rw [hκ, mul_zero, add_zero] at hhi
  set a := w + wulffPolyYSum P
  set σ := (q - a).1 * Real.cos t.1 + (q - a).2 * Real.sin t.1 with hσ
  have hpar : q - a = σ • wulffPolyDir t.1 :=
    wct_parallel (q - a) t.1 (by rw [wct_cross_sub_left]; linarith)
  have hqa : q = a + σ • wulffPolyDir t.1 := by rw [← hpar]; abel
  obtain ⟨hv1, hv2⟩ := wct_vert_mem P t Q w
  rw [← hT] at hv1 hv2
  rcases hlo.eq_or_lt with h0 | h0
  · left; rw [hqa, ← h0, zero_smul, add_zero]; exact hv1
  rcases hhi.eq_or_lt with h1 | h1
  · left; rw [hqa, h1]; exact hv2
  right
  have hy0 : 0 < t.2.2 := by linarith
  refine ⟨P, t, Q, hT, hy0, σ / t.2.2, ⟨div_pos h0 hy0, (div_lt_one hy0).2 h1⟩, ?_⟩
  rw [hqa, div_mul_cancel₀ _ hy0.ne']


/-! ### Part B: analytic lemmas -/

/-- The derivative of any `γ : ℝ → ℝ²` vanishes at almost every time where `γ` takes a given
value: isolated points of the level set are countable, and at an accumulation point the
derivative (if it exists) is zero. -/
theorem wct_deriv_zero_ae (γ : ℝ → ℝ × ℝ) (v : ℝ × ℝ) : ∀ᵐ τ, γ τ = v → deriv γ τ = 0 := by
  set S := {τ : ℝ | γ τ = v}
  have hc : {x ∈ S | 𝓝[S ∩ Ioi x] x = ⊥}.Countable := countable_setOfPred_isolated_right_within
  rw [ae_iff]
  refine measure_mono_null ?_ (hc.measure_zero volume)
  intro τ hτ
  simp only [Classical.not_imp, Set.mem_setOf_eq] at hτ
  refine ⟨hτ.1, ?_⟩
  by_contra hne
  apply hτ.2
  apply deriv_zero_of_frequently_const (c := v)
  rw [Filter.frequently_iff_neBot]
  have hle : 𝓝[S ∩ Ioi τ] τ ≤ 𝓝[≠] τ ⊓ 𝓟 {y | γ y = v} := by
    refine le_inf (nhdsWithin_mono τ fun x hx => ne_of_gt hx.2) ?_
    exact le_principal_iff.2 (mem_of_superset self_mem_nhdsWithin inter_subset_left)
  exact @Filter.NeBot.mono _ _ _ ⟨hne⟩ hle

/-- `h_S(γ')` is interval integrable on `[0,1]` for a bounded `S ∋ 0` and an absolutely
continuous curve. -/
theorem wct_supp_ii (S : Set (ℝ × ℝ)) (hS : Bornology.IsBounded S) (h0 : (0 : ℝ × ℝ) ∈ S)
    (γ : ℝ → ℝ × ℝ) (h1 : AbsolutelyContinuousOnInterval (fun t => (γ t).1) 0 1)
    (h2 : AbsolutelyContinuousOnInterval (fun t => (γ t).2) 0 1) :
    IntervalIntegrable (fun τ => wulffSetSupportVec S (deriv γ τ)) volume 0 1 := by
  obtain ⟨R, hR⟩ := hS.exists_norm_le
  have hg := (wca_ftc h1 h2 0 1 le_rfl zero_le_one le_rfl).1
  refine wca_ii_of_le zero_le_one ((hg.norm).const_mul (2 * R)) ?_ ?_
  · exact (wcv_supp_continuous hR h0).comp_aestronglyMeasurable hg.1.aestronglyMeasurable
  · intro t _
    rw [Real.norm_eq_abs]
    exact wcl_supp_abs_le hR h0 _

/-- `γ × γ'` is interval integrable on `[0,1]` for an absolutely continuous curve. -/
theorem wct_area_ii (γ : ℝ → ℝ × ℝ) (h1 : AbsolutelyContinuousOnInterval (fun t => (γ t).1) 0 1)
    (h2 : AbsolutelyContinuousOnInterval (fun t => (γ t).2) 0 1) :
    IntervalIntegrable (fun τ => wulffPolyCross (γ τ) (deriv γ τ)) volume 0 1 := by
  have hg := (wca_ftc h1 h2 0 1 le_rfl zero_le_one le_rfl).1
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (wca_continuousOn h1 h2)
  refine wca_ii_of_le zero_le_one ((hg.norm).const_mul (2 * B)) ?_ ?_
  · have hγm : AEStronglyMeasurable γ (volume.restrict (Ioc (0 : ℝ) 1)) :=
      ((wca_continuousOn h1 h2).aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    have hgm := hg.1.aestronglyMeasurable
    unfold wulffPolyCross
    exact (hγm.fst.mul hgm.snd).sub (hγm.snd.mul hgm.fst)
  · intro t ht
    have h3 := wcv_cross_abs_le (γ t) (deriv γ t)
    have hb := hB t (Ioc_subset_Icc_self ht)
    rw [Real.norm_eq_abs]
    have := norm_nonneg (deriv γ t)
    nlinarith

/-- **Support identity in the equality case.** If the curve stays in `c + λS` (`λ ≥ 0`) and
`2A(γ) = λ E_S(γ)`, then at almost every time `(γ − c) × γ' = λ h_S(γ')`. -/
theorem wct_support_ae (S : Set (ℝ × ℝ)) (hS : Bornology.IsBounded S) (h0 : (0 : ℝ × ℝ) ∈ S)
    (γ : ℝ → ℝ × ℝ) (h1 : AbsolutelyContinuousOnInterval (fun t => (γ t).1) 0 1)
    (h2 : AbsolutelyContinuousOnInterval (fun t => (γ t).2) 0 1) (hcl : γ 0 = γ 1)
    (c : ℝ × ℝ) (lam : ℝ) (hlam : 0 ≤ lam)
    (hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∃ q ∈ S, γ s = c + lam • q)
    (hA : wulffCurveArea2 γ = lam * wulffCurveEnergy S γ) :
    ∀ᵐ τ, τ ∈ Icc (0 : ℝ) 1 →
      wulffPolyCross (γ τ - c) (deriv γ τ) = lam * wulffSetSupportVec S (deriv γ τ) := by
  obtain ⟨R, hR⟩ := hS.exists_norm_le
  obtain ⟨hg, hftc⟩ := wca_ftc h1 h2 0 1 le_rfl zero_le_one le_rfl
  have i1 := wct_supp_ii S hS h0 γ h1 h2
  have i2 := wct_area_ii γ h1 h2
  have i3 := wcl_cross_ii c hg
  set f : ℝ → ℝ := fun τ =>
    lam * wulffSetSupportVec S (deriv γ τ) - wulffPolyCross (γ τ - c) (deriv γ τ) with hf
  have hfe : f = fun τ => lam * wulffSetSupportVec S (deriv γ τ) -
      (wulffPolyCross (γ τ) (deriv γ τ) - wulffPolyCross c (deriv γ τ)) := by
    funext τ; simp only [hf]; rw [wct_cross_sub_left]
  have hfi : IntervalIntegrable f volume 0 1 := by
    rw [hfe]; exact (i1.const_mul lam).sub (i2.sub i3)
  have hc0 : ∫ τ in (0 : ℝ)..1, wulffPolyCross c (deriv γ τ) = 0 := by
    rw [← wcv_cross_integral c hg, ← hftc, ← hcl, sub_self]
    simp [wulffPolyCross]
  have hint : ∫ τ in (0 : ℝ)..1, f τ = 0 := by
    rw [hfe, intervalIntegral.integral_sub (i1.const_mul lam) (i2.sub i3),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub i2 i3, hc0]
    unfold wulffCurveArea2 wulffCurveEnergy at hA
    rw [sub_zero, ← hA, sub_self]
  have hnn : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ f τ := by
    intro τ hτ
    obtain ⟨q, hq, hγq⟩ := hmem τ hτ
    simp only [hf, hγq, add_sub_cancel_left, wct_cross_smul_left]
    have := wcv_le_supp hR (deriv γ τ) hq
    nlinarith
  have hnn' : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1 ∪ Ioc 1 0)] f := by
    rw [Ioc_eq_empty (by norm_num : ¬ (1 : ℝ) < 0), union_empty]
    exact (ae_restrict_iff' measurableSet_Ioc).2
      (Filter.Eventually.of_forall fun τ hτ => hnn τ (Ioc_subset_Icc_self hτ))
  have hz := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae hnn' hfi).1 hint
  rw [Ioc_eq_empty (by norm_num : ¬ (1 : ℝ) < 0), union_empty] at hz
  have hae : ∀ᵐ τ, τ ∈ Ioc (0 : ℝ) 1 → f τ = 0 := (ae_restrict_iff' measurableSet_Ioc).1 hz
  filter_upwards [hae, Measure.ae_ne volume 0] with τ hτ hne hτI
  have := hτ ⟨lt_of_le_of_ne hτI.1 (Ne.symm hne), hτI.2⟩
  simp only [hf] at this
  linarith

/-- Support functions are monotone in the set. -/
theorem wct_supp_mono {S S' : Set (ℝ × ℝ)} (hSS : S ⊆ S') (hS' : Bornology.IsBounded S')
    (hne : S.Nonempty) (u : ℝ × ℝ) : wulffSetSupportVec S u ≤ wulffSetSupportVec S' u := by
  obtain ⟨R, hR⟩ := hS'.exists_norm_le
  exact csSup_le_csSup (wcv_bdd hR u) (hne.image _) (image_mono hSS)

/-- The indicator of `{τ : γ(τ) ∈ S}` times an integrable function is integrable on `[0,1]`, for a
measurable `S` and `γ` continuous on `[0,1]`. -/
theorem wct_indicator_ii (γ : ℝ → ℝ × ℝ) (hγ : ContinuousOn γ (Icc 0 1)) (S : Set (ℝ × ℝ))
    (hS : MeasurableSet S) (f : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable ({τ | γ τ ∈ S}.indicator f) volume 0 1 := by
  set Γ : ℝ → ℝ × ℝ := fun τ => γ (Set.projIcc (0 : ℝ) 1 zero_le_one τ)
  have hΓ : Continuous Γ :=
    hγ.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
      (fun τ => (Set.projIcc (0 : ℝ) 1 zero_le_one τ).2)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hf ⊢
  have h := hf.indicator (hΓ.measurable hS)
  refine h.congr_fun (fun τ hτ => ?_) measurableSet_Ioc
  have : Γ τ = γ τ := by
    simp only [Γ, Set.projIcc_of_mem zero_le_one (Ioc_subset_Icc_self hτ)]
  by_cases h : γ τ ∈ S
  · rw [Set.indicator_of_mem (show τ ∈ Γ ⁻¹' S by rw [Set.mem_preimage, this]; exact h),
      Set.indicator_of_mem (show τ ∈ {τ | γ τ ∈ S} from h)]
  · rw [Set.indicator_of_notMem (show τ ∉ Γ ⁻¹' S by rw [Set.mem_preimage, this]; exact h),
      Set.indicator_of_notMem (show τ ∉ {τ | γ τ ∈ S} from h)]

/-- The linear map `p ↦ (⟨p, d(φ)⟩, p × d(φ))`, of determinant `−1`. -/
noncomputable def wctRot (φ : ℝ) : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ :=
  LinearMap.prod (Real.cos φ • LinearMap.fst ℝ ℝ ℝ + Real.sin φ • LinearMap.snd ℝ ℝ ℝ)
    (Real.sin φ • LinearMap.fst ℝ ℝ ℝ - Real.cos φ • LinearMap.snd ℝ ℝ ℝ)

theorem wct_rot_apply (φ : ℝ) (p : ℝ × ℝ) :
    wctRot φ p = (p.1 * Real.cos φ + p.2 * Real.sin φ, wulffPolyCross p (wulffPolyDir φ)) := by
  ext <;> simp [wctRot, wulffPolyCross, wulffPolyDir] <;> ring

theorem wct_rot_det (φ : ℝ) : LinearMap.det (wctRot φ) = -1 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
    wct_rot_apply, Module.Basis.coe_finTwoProd_repr, wulffPolyCross, wulffPolyDir]
  simp
  linear_combination -(Real.sin_sq_add_cos_sq φ)

/-- **Cap estimate.** The part of `W` above the line `p × d = γ − ε` of a facet of length `y` has
area at most `ε (y + 2Cε)`. -/
theorem wct_cap (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (P : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ) (Q : List (ℝ × ℝ × ℝ))
    (hT : T = P ++ t :: Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0,
      (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal ≤
        (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T} ∩
          {p | wulffPolyCross p (wulffPolyDir t.1) ≤
            wulffPolyCross (w + wulffPolyYSum P) (wulffPolyDir t.1) - ε})).toReal +
          ε * (t.2.2 + 2 * C * ε) := by
  obtain ⟨C, hC0, hC⟩ := wct_lateral w T hA hy hY P t Q hT
  refine ⟨C, hC0, fun ε hε => ?_⟩
  have hyt : 0 ≤ t.2.2 := hy t (by rw [hT]; simp)
  have hhalf := wct_halfplane w T hA hy hY P t Q hT
  have hWb : Bornology.IsBounded (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) :=
    ((wulffPolyVerts w T).finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isBounded
  obtain ⟨W, hW⟩ : ∃ S : Set (ℝ × ℝ), S = convexHull ℝ {u | u ∈ wulffPolyVerts w T} := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ × ℝ, a = w + wulffPolyYSum P := ⟨_, rfl⟩
  rw [← hW, ← ha] at hC hhalf ⊢
  rw [← hW] at hWb
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = wulffPolyCross a (wulffPolyDir t.1) := ⟨_, rfl⟩
  rw [← hg] at hC hhalf ⊢
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = a.1 * Real.cos t.1 + a.2 * Real.sin t.1 := ⟨_, rfl⟩
  have hsub : W ⊆ (W ∩ {p | wulffPolyCross p (wulffPolyDir t.1) ≤ g - ε}) ∪
      (wctRot t.1) ⁻¹' (Icc (α - C * ε) (α + t.2.2 + C * ε) ×ˢ Icc (g - ε) g) := by
    intro p hp
    by_cases hpl : wulffPolyCross p (wulffPolyDir t.1) ≤ g - ε
    · exact Or.inl ⟨hp, hpl⟩
    right
    have hle := hhalf p hp
    obtain ⟨hlo, hhi⟩ := hC p hp
    push_neg at hpl
    have hκ : g - wulffPolyCross p (wulffPolyDir t.1) ≤ ε := by linarith
    have hCk : C * (g - wulffPolyCross p (wulffPolyDir t.1)) ≤ C * ε :=
      mul_le_mul_of_nonneg_left hκ hC0
    have hdot : p.1 * Real.cos t.1 + p.2 * Real.sin t.1 =
        α + ((p - a).1 * Real.cos t.1 + (p - a).2 * Real.sin t.1) := by
      rw [hα]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
    simp only [Set.mem_preimage, wct_rot_apply, Set.mem_prod, Set.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, hle⟩
    · rw [hdot]; linarith
    · rw [hdot]; linarith
    · linarith
  haveI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hbox : volume ((wctRot t.1) ⁻¹' (Icc (α - C * ε) (α + t.2.2 + C * ε) ×ˢ Icc (g - ε) g)) =
      ENNReal.ofReal (ε * (t.2.2 + 2 * C * ε)) := by
    rw [MeasureTheory.Measure.addHaar_preimage_linearMap _ (by rw [wct_rot_det]; norm_num),
      wct_rot_det, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    simp only [inv_neg, inv_one, abs_neg, abs_one, ENNReal.ofReal_one, one_mul]
    have h1 : 0 ≤ α + t.2.2 + C * ε - (α - C * ε) := by
      have := mul_nonneg hC0 hε.le; linarith
    rw [← ENNReal.ofReal_mul h1]
    congr 1
    ring
  have hfin : volume (W ∩ {p | wulffPolyCross p (wulffPolyDir t.1) ≤ g - ε}) ≠ ⊤ :=
    (hWb.subset inter_subset_left).measure_lt_top.ne
  have hm : volume W ≤ volume (W ∩ {p | wulffPolyCross p (wulffPolyDir t.1) ≤ g - ε}) +
      ENNReal.ofReal (ε * (t.2.2 + 2 * C * ε)) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hbox]))
  have hX : 0 ≤ ε * (t.2.2 + 2 * C * ε) := by
    have := mul_nonneg hC0 hε.le; positivity
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩) hm
  rwa [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hX] at this

/-- **Perturbation of the Wulff shape (one facet pushed in).** In the equality case
`E_W(γ)² = 2A(γ)·2|W|`, if cutting `W` by `p × d ≤ g − ε` loses at most `ε (y + 2Cε)` of area and
lowers the energy density by at least `ε ρ`, then `E_W(γ) ∫ρ ≤ 2A(γ) y`. -/
theorem wct_perturb (W : Set (ℝ × ℝ)) (hWb : Bornology.IsBounded W)
    (h0 : (0 : ℝ × ℝ) ∈ interior W) (γ : ℝ → ℝ × ℝ)
    (h1 : AbsolutelyContinuousOnInterval (fun t => (γ t).1) 0 1)
    (h2 : AbsolutelyContinuousOnInterval (fun t => (γ t).2) 0 1) (hcl : γ 0 = γ 1)
    (d : ℝ × ℝ) (g y C : ℝ) (hg : 0 < g) (hC : 0 ≤ C)
    (hcap : ∀ ε > 0, (volume W).toReal ≤
      (volume (W ∩ {p | wulffPolyCross p d ≤ g - ε})).toReal + ε * (y + 2 * C * ε))
    (ρ : ℝ → ℝ) (hρi : IntervalIntegrable ρ volume 0 1)
    (hρ : ∀ ε, 0 < ε → ε < g → ∀ᵐ τ, τ ∈ Icc (0 : ℝ) 1 →
      wulffSetSupportVec (W ∩ {p | wulffPolyCross p d ≤ g - ε}) (deriv γ τ) ≤
        wulffSetSupportVec W (deriv γ τ) - ε * ρ τ)
    (hA0 : 0 < wulffCurveArea2 γ)
    (hEq : wulffCurveEnergy W γ ^ 2 = wulffCurveArea2 γ * (2 * (volume W).toReal)) :
    wulffCurveEnergy W γ * (∫ τ in (0 : ℝ)..1, ρ τ) ≤ wulffCurveArea2 γ * y := by
  have hW0 : (0 : ℝ × ℝ) ∈ W := interior_subset h0
  have hcont : Continuous fun p : ℝ × ℝ => wulffPolyCross p d := by
    unfold wulffPolyCross; fun_prop
  have key : ∀ ε, 0 < ε → ε < g →
      2 * wulffCurveEnergy W γ * (∫ τ in (0 : ℝ)..1, ρ τ) ≤
        2 * wulffCurveArea2 γ * (y + 2 * C * ε) + ε * (∫ τ in (0 : ℝ)..1, ρ τ) ^ 2 := by
    intro ε hε hεg
    obtain ⟨Wε, hWε⟩ : ∃ S : Set (ℝ × ℝ), S = W ∩ {p | wulffPolyCross p d ≤ g - ε} := ⟨_, rfl⟩
    have hcapε := hcap ε hε
    have hρε := hρ ε hε hεg
    rw [← hWε] at hcapε hρε
    have hb : Bornology.IsBounded Wε := hWε ▸ hWb.subset inter_subset_left
    have h0ε : (0 : ℝ × ℝ) ∈ interior Wε := by
      rw [hWε, interior_inter]
      refine ⟨h0, mem_interior_iff_mem_nhds.2 (mem_of_superset
        ((isOpen_lt hcont continuous_const).mem_nhds (show wulffPolyCross 0 d < g - ε by
          simp [wulffPolyCross]; linarith)) fun p hp => by
          show wulffPolyCross p d ≤ g - ε; exact le_of_lt hp)⟩
    have hWε0 : (0 : ℝ × ℝ) ∈ Wε := interior_subset h0ε
    have hWulff := wulff_curve_energy_sq_absCont Wε hb h0ε γ h1 h2 hcl
    obtain ⟨Rε, hRε⟩ := hb.exists_norm_le
    have hEε0 : 0 ≤ wulffCurveEnergy Wε γ := by
      unfold wulffCurveEnergy
      refine intervalIntegral.integral_nonneg zero_le_one fun τ _ => ?_
      have := wcv_le_supp hRε (deriv γ τ) hWε0
      simpa [wulffPolyCross] using this
    have iε := wct_supp_ii Wε hb hWε0 γ h1 h2
    have iW := wct_supp_ii W hWb hW0 γ h1 h2
    have hle : wulffCurveEnergy Wε γ ≤
        wulffCurveEnergy W γ - ε * ∫ τ in (0 : ℝ)..1, ρ τ := by
      have : wulffCurveEnergy W γ - ε * ∫ τ in (0 : ℝ)..1, ρ τ =
          ∫ τ in (0 : ℝ)..1, (wulffSetSupportVec W (deriv γ τ) - ε * ρ τ) := by
        rw [intervalIntegral.integral_sub iW (hρi.const_mul ε),
          intervalIntegral.integral_const_mul]
        unfold wulffCurveEnergy
        rfl
      rw [this]
      exact intervalIntegral.integral_mono_ae_restrict zero_le_one iε (iW.sub (hρi.const_mul ε))
        ((ae_restrict_iff' measurableSet_Icc).2 hρε)
    have hsq := pow_le_pow_left₀ hEε0 hle 2
    have h3 : wulffCurveArea2 γ * (2 * ((volume W).toReal - ε * (y + 2 * C * ε))) ≤
        (wulffCurveEnergy W γ - ε * ∫ τ in (0 : ℝ)..1, ρ τ) ^ 2 := by
      have : wulffCurveArea2 γ * (2 * ((volume W).toReal - ε * (y + 2 * C * ε))) ≤
          wulffCurveArea2 γ * (2 * (volume Wε).toReal) :=
        mul_le_mul_of_nonneg_left (by linarith) hA0.le
      linarith
    have h4 : ε * (2 * wulffCurveEnergy W γ * (∫ τ in (0 : ℝ)..1, ρ τ)) ≤
        ε * (2 * wulffCurveArea2 γ * (y + 2 * C * ε) + ε * (∫ τ in (0 : ℝ)..1, ρ τ) ^ 2) := by
      nlinarith
    exact le_of_mul_le_mul_left h4 hε
  generalize wulffCurveEnergy W γ = E at key ⊢
  generalize (∫ τ in (0 : ℝ)..1, ρ τ) = ℓ at key ⊢
  generalize wulffCurveArea2 γ = A at key hA0 ⊢
  by_contra hcon
  push_neg at hcon
  have hX : 0 < 2 * E * ℓ - 2 * A * y := by linarith
  have hK : 0 ≤ 4 * A * C + ℓ ^ 2 := by
    have := mul_nonneg hA0.le hC; nlinarith [sq_nonneg ℓ]
  have hK1 : 0 < 2 * (4 * A * C + ℓ ^ 2 + 1) := by linarith
  obtain ⟨ε, hε, hεg, hεX⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < g ∧
      ε * (2 * (4 * A * C + ℓ ^ 2 + 1)) ≤ 2 * E * ℓ - 2 * A * y := by
    refine ⟨min (g / 2) ((2 * E * ℓ - 2 * A * y) / (2 * (4 * A * C + ℓ ^ 2 + 1))),
      lt_min (by linarith) (div_pos hX hK1), lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
    have h := min_le_right (g / 2) ((2 * E * ℓ - 2 * A * y) / (2 * (4 * A * C + ℓ ^ 2 + 1)))
    rwa [le_div_iff₀ hK1] at h
  have := key ε hε hεg
  nlinarith [mul_nonneg (mul_nonneg hA0.le hC) hε.le, mul_nonneg hε.le (sq_nonneg ℓ)]


/-! ### Part C: the equality case, tangents and facet lengths -/

/-- Times at which the curve is in the relative interior of the facet of `c + λW` with start
vertex `c + λa` and entry `t`. -/
def wctFacetTimes (γ : ℝ → ℝ × ℝ) (c : ℝ × ℝ) (lam : ℝ) (a : ℝ × ℝ) (t : ℝ × ℝ × ℝ) : Set ℝ :=
  {τ | ∃ s ∈ Ioo (0 : ℝ) 1, γ τ = c + lam • (a + (s * t.2.2) • wulffPolyDir t.1)}

/-- Speed along the facet direction, restricted to the facet times. -/
noncomputable def wctFacetSpeed (γ : ℝ → ℝ × ℝ) (c : ℝ × ℝ) (lam : ℝ) (a : ℝ × ℝ)
    (t : ℝ × ℝ × ℝ) (τ : ℝ) : ℝ :=
  (wctFacetTimes γ c lam a t).indicator
    (fun τ => (deriv γ τ).1 * Real.cos t.1 + (deriv γ τ).2 * Real.sin t.1) τ

/-- Common set-up of the equality case: translation `c` from SF-09.18, `λ > 0`, `2A = λE`,
`E² = 2A·2|W|`, and the a.e. support identity `(γ − c) × γ' = λ h_W(γ')`. -/
theorem wct_setup (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace w (wulffPolyEdgesY T))
    (hγ : ∀ t ∈ T, 0 < wulffSupportFn w T t.1) (W : Set (ℝ × ℝ))
    (hWdef : W = convexHull ℝ {u | u ∈ wulffPolyVerts w T}) (γ : ℝ → ℝ × ℝ)
    (h1 : AbsolutelyContinuousOnInterval (fun t => (γ t).1) 0 1)
    (h2 : AbsolutelyContinuousOnInterval (fun t => (γ t).2) 0 1) (hcl : γ 0 = γ 1)
    (hA0 : 0 < wulffCurveArea2 γ)
    (hD : wulffCurveEnergy W γ ^ 2 ≤ wulffCurveArea2 γ * (2 * (volume W).toReal))
    (lam : ℝ) (hlam : lam = wulffCurveEnergy W γ / (2 * (volume W).toReal)) :
    ∃ c : ℝ × ℝ,
      convexHull ℝ (γ '' Icc (0 : ℝ) 1) = (fun q => c + lam • q) '' W ∧
      (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ (fun q => c + lam • q) '' frontier W) ∧
      0 < lam ∧ wulffCurveArea2 γ = lam * wulffCurveEnergy W γ ∧
      wulffCurveEnergy W γ ^ 2 = wulffCurveArea2 γ * (2 * (volume W).toReal) ∧
      (volume W).toReal = wulffPolyShoelace w (wulffPolyEdgesY T) / 2 ∧
      ∀ᵐ τ, τ ∈ Icc (0 : ℝ) 1 →
        wulffPolyCross (γ τ - c) (deriv γ τ) = lam * wulffSetSupportVec W (deriv γ τ) := by
  have hWc : IsCompact W := by
    rw [hWdef]; exact (wulffPolyVerts w T).finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hWb : Bornology.IsBounded W := hWc.isBounded
  have h0int : (0 : ℝ × ℝ) ∈ interior W := by
    rw [hWdef]; exact wct_zero_interior w T hA hy hY hγ
  have h0W : (0 : ℝ × ℝ) ∈ W := interior_subset h0int
  have hV : (volume W).toReal = wulffPolyShoelace w (wulffPolyEdgesY T) / 2 := by
    rw [hWdef, wulff_polygon_volume_eq w T hA hy hY hW, ENNReal.toReal_ofReal (by linarith)]
  have hVpos : 0 < (volume W).toReal := by rw [hV]; linarith
  obtain ⟨R, hR⟩ := hWb.exists_norm_le
  have hE0 : 0 ≤ wulffCurveEnergy W γ := by
    unfold wulffCurveEnergy
    exact intervalIntegral.integral_nonneg zero_le_one fun τ _ => by
      simpa [wulffPolyCross] using wcv_le_supp hR (deriv γ τ) h0W
  have hWulff := wulff_curve_energy_sq_absCont W hWb h0int γ h1 h2 hcl
  have hEq := le_antisymm hD hWulff
  have hEpos : 0 < wulffCurveEnergy W γ := by
    rcases hE0.eq_or_lt with h | h
    · exfalso
      rw [← h] at hEq
      have := mul_pos hA0 (by linarith : (0 : ℝ) < 2 * (volume W).toReal)
      nlinarith
    · exact h
  have hlampos : 0 < lam := by rw [hlam]; exact div_pos hEpos (mul_pos two_pos hVpos)
  have hAl : wulffCurveArea2 γ = lam * wulffCurveEnergy W γ := by
    rw [hlam, div_mul_eq_mul_div, eq_div_iff (mul_pos two_pos hVpos).ne']
    nlinarith [hEq]
  have hD' := hD
  rw [hWdef] at hD'
  obtain ⟨c, hc1, hc2⟩ := wulff_curve_equality w T hA hy hY hW hγ γ h1 h2 hcl hA0 hD'
  rw [← hWdef, ← hlam] at hc1 hc2
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∃ q ∈ W, γ s = c + lam • q := by
    intro s hs
    obtain ⟨q, hq, e⟩ := hc2 s hs
    refine ⟨q, ?_, e.symm⟩
    have := frontier_subset_closure hq
    rwa [hWc.isClosed.closure_eq] at this
  exact ⟨c, hc1, hc2, hlampos, hAl, hEq, hV,
    wct_support_ae W hWb h0W γ h1 h2 hcl c lam hlampos.le hmem hAl⟩

/-- Direction of the tangent on the relative interior of a facet (deterministic step). -/
theorem wct_facet_dir (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hγ : ∀ t ∈ T, 0 < wulffSupportFn w T t.1)
    (c u z : ℝ × ℝ) (lam : ℝ) (hlam : 0 < lam)
    (hid : wulffPolyCross (z - c) u =
      lam * wulffSetSupportVec (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) u)
    (P : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ) (Q : List (ℝ × ℝ × ℝ)) (hT : T = P ++ t :: Q)
    (hy0 : 0 < t.2.2) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hz : z = c + lam • (w + wulffPolyYSum P + (s * t.2.2) • wulffPolyDir t.1)) :
    ∃ r : ℝ, 0 ≤ r ∧ u = r • wulffPolyDir t.1 := by
  have hWb : Bornology.IsBounded (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) :=
    ((wulffPolyVerts w T).finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isBounded
  obtain ⟨R, hR⟩ := hWb.exists_norm_le
  obtain ⟨hv1, hv2⟩ := wct_vert_mem P t Q w
  rw [← hT] at hv1 hv2
  have ha := subset_convexHull ℝ {u | u ∈ wulffPolyVerts w T} hv1
  have hb := subset_convexHull ℝ {u | u ∈ wulffPolyVerts w T} hv2
  have h0 := interior_subset (wct_zero_interior w T hA hy hY hγ)
  have hg := wct_supp_pos w T hA hy hY hγ P t Q hT
  generalize w + wulffPolyYSum P = a at hv1 hv2 ha hb hg hz
  rw [hz, add_sub_cancel_left, wct_cross_smul_left] at hid
  have hq := mul_left_cancel₀ hlam.ne' hid
  -- `q = a + (s y) d` maximises `p × u` over `W`
  have e1 := wcv_le_supp hR u ha
  have e2 := wcv_le_supp hR u hb
  have e3 := wcv_le_supp hR u h0
  rw [← hq] at e1 e2 e3
  simp only [wct_cross_add_left, wct_cross_smul_left] at e1 e2 e3
  set x := wulffPolyCross (wulffPolyDir t.1) u
  have hsy : 0 < s * t.2.2 := mul_pos hs.1 hy0
  have hsy' : 0 < (1 - s) * t.2.2 := mul_pos (by linarith [hs.2]) hy0
  have hx : x = 0 := by
    apply le_antisymm
    · nlinarith
    · nlinarith
  have hux : wulffPolyCross u (wulffPolyDir t.1) = 0 := by
    have : wulffPolyCross u (wulffPolyDir t.1) = -x := by
      simp only [x, wulffPolyCross]; ring
    rw [this, hx, neg_zero]
  have hpar := wct_parallel u t.1 hux
  refine ⟨u.1 * Real.cos t.1 + u.2 * Real.sin t.1, ?_, hpar⟩
  -- sign from `0 ∈ W`
  set r := u.1 * Real.cos t.1 + u.2 * Real.sin t.1
  have e4 : wulffPolyCross a u = r * wulffPolyCross a (wulffPolyDir t.1) := by
    conv_lhs => rw [hpar]
    rw [wct_cross_smul_right]
  have e5 : wulffPolyCross (0 : ℝ × ℝ) u = 0 := by simp [wulffPolyCross]
  rw [e5, e4, hx, mul_zero, add_zero] at e3
  by_contra hr
  push_neg at hr
  nlinarith

/-- On the facet times the facet speed is nonnegative and `γ' = speed · d` (deterministic step). -/
theorem wct_speed_facts (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hγ : ∀ t ∈ T, 0 < wulffSupportFn w T t.1)
    (γ : ℝ → ℝ × ℝ) (c : ℝ × ℝ) (lam : ℝ) (hlam : 0 < lam) (τ : ℝ)
    (hid : wulffPolyCross (γ τ - c) (deriv γ τ) =
      lam * wulffSetSupportVec (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) (deriv γ τ))
    (hv : ∀ v ∈ wulffPolyVerts w T, γ τ = c + lam • v → deriv γ τ = 0)
    (P : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ) (Q : List (ℝ × ℝ × ℝ)) (hT : T = P ++ t :: Q)
    (hF : τ ∈ wctFacetTimes γ c lam (w + wulffPolyYSum P) t) :
    0 ≤ (deriv γ τ).1 * Real.cos t.1 + (deriv γ τ).2 * Real.sin t.1 ∧
      deriv γ τ = ((deriv γ τ).1 * Real.cos t.1 + (deriv γ τ).2 * Real.sin t.1) •
        wulffPolyDir t.1 := by
  obtain ⟨s, hs, hz⟩ := hF
  rcases (hy t (by rw [hT]; simp)).eq_or_lt with h0 | h0
  · have hv1 := (wct_vert_mem P t Q w).1
    rw [← hT] at hv1
    have : deriv γ τ = 0 := hv _ hv1 (by rw [hz, ← h0, mul_zero, zero_smul, add_zero])
    rw [this]; simp
  · obtain ⟨r, hr, hu⟩ :=
      wct_facet_dir w T hA hy hY hγ c (deriv γ τ) (γ τ) lam hlam hid P t Q hT h0 s hs hz
    rw [hu, wct_dot_dir]
    exact ⟨hr, rfl⟩

theorem wct_speed_nonneg (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hγ : ∀ t ∈ T, 0 < wulffSupportFn w T t.1)
    (γ : ℝ → ℝ × ℝ) (c : ℝ × ℝ) (lam : ℝ) (hlam : 0 < lam) (τ : ℝ)
    (hid : wulffPolyCross (γ τ - c) (deriv γ τ) =
      lam * wulffSetSupportVec (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) (deriv γ τ))
    (hv : ∀ v ∈ wulffPolyVerts w T, γ τ = c + lam • v → deriv γ τ = 0)
    (P : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ) (Q : List (ℝ × ℝ × ℝ)) (hT : T = P ++ t :: Q) :
    0 ≤ wctFacetSpeed γ c lam (w + wulffPolyYSum P) t τ := by
  unfold wctFacetSpeed
  by_cases hF : τ ∈ wctFacetTimes γ c lam (w + wulffPolyYSum P) t
  · rw [Set.indicator_of_mem hF]
    exact (wct_speed_facts w T hA hy hY hγ γ c lam hlam τ hid hv P t Q hT hF).1
  · rw [Set.indicator_of_notMem hF]

/-- The facet speed is interval integrable on `[0,1]`. -/
theorem wct_speed_ii (γ : ℝ → ℝ × ℝ) (h1 : AbsolutelyContinuousOnInterval (fun t => (γ t).1) 0 1)
    (h2 : AbsolutelyContinuousOnInterval (fun t => (γ t).2) 0 1) (c : ℝ × ℝ) (lam : ℝ)
    (hlam : 0 < lam) (a : ℝ × ℝ) (t : ℝ × ℝ × ℝ) :
    IntervalIntegrable (wctFacetSpeed γ c lam a t) volume 0 1 := by
  have hS : MeasurableSet
      ((fun s : ℝ => c + lam • (a + (s * t.2.2) • wulffPolyDir t.1)) '' Ioo 0 1) := by
    rcases eq_or_ne t.2.2 0 with h0 | h0
    · apply Set.Subsingleton.measurableSet
      rintro _ ⟨s, -, rfl⟩ _ ⟨s', -, rfl⟩
      simp [h0]
    · refine measurableSet_Ioo.image_of_continuousOn_injOn (by fun_prop) ?_
      intro s _ s' _ hss
      have e1 := congrArg Prod.fst hss
      have e2 := congrArg Prod.snd hss
      simp only [wulffPolyDir, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] at e1 e2
      have : lam * t.2.2 * (s - s') = 0 := by
        linear_combination Real.cos t.1 * e1 + Real.sin t.1 * e2 -
          lam * t.2.2 * (s - s') * Real.sin_sq_add_cos_sq t.1
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (mul_ne_zero hlam.ne' h0)
      · linarith
  have hg := (wca_ftc h1 h2 0 1 le_rfl zero_le_one le_rfl).1
  have hgd : IntervalIntegrable
      (fun τ => (deriv γ τ).1 * Real.cos t.1 + (deriv γ τ).2 * Real.sin t.1) volume 0 1 := by
    have := wcl_cross_ii (Real.sin t.1, -Real.cos t.1) hg
    have e : (fun τ => wulffPolyCross (Real.sin t.1, -Real.cos t.1) (deriv γ τ)) =
        fun τ => (deriv γ τ).1 * Real.cos t.1 + (deriv γ τ).2 * Real.sin t.1 := by
      funext τ; simp only [wulffPolyCross]; ring
    rwa [e] at this
  have := wct_indicator_ii γ (wca_continuousOn h1 h2) _ hS _ hgd
  have he : {τ | γ τ ∈ (fun s : ℝ => c + lam • (a + (s * t.2.2) • wulffPolyDir t.1)) '' Ioo 0 1} =
      wctFacetTimes γ c lam a t := by
    ext τ
    simp only [Set.mem_setOf_eq, Set.mem_image, wctFacetTimes]
    exact ⟨fun ⟨s, hs, e⟩ => ⟨s, hs, e.symm⟩, fun ⟨s, hs, e⟩ => ⟨s, hs, e.symm⟩⟩
  rw [he] at this
  exact this


/-- **Facet lengths in the equality case.** Each facet of `c + λW` is traversed with total speed
`λ yᵢ` along its direction: the upper bound comes from pushing the facet in (SF-09.17 for the cut
shape, `wct_perturb`, `wct_cap`); summing the energies over the facets (the curve lies on
`∂(c + λW)`, vertices are crossed with zero speed) forces equality on every facet. -/
theorem wct_lengths (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace w (wulffPolyEdgesY T))
    (hγ : ∀ t ∈ T, 0 < wulffSupportFn w T t.1) (W : Set (ℝ × ℝ))
    (hWdef : W = convexHull ℝ {u | u ∈ wulffPolyVerts w T}) (γ : ℝ → ℝ × ℝ)
    (h1 : AbsolutelyContinuousOnInterval (fun t => (γ t).1) 0 1)
    (h2 : AbsolutelyContinuousOnInterval (fun t => (γ t).2) 0 1) (hcl : γ 0 = γ 1)
    (hA0 : 0 < wulffCurveArea2 γ) (c : ℝ × ℝ) (lam : ℝ)
    (hlam : lam = wulffCurveEnergy W γ / (2 * (volume W).toReal))
    (hc2 : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ (fun q => c + lam • q) '' frontier W)
    (hlampos : 0 < lam) (hAl : wulffCurveArea2 γ = lam * wulffCurveEnergy W γ)
    (hEq : wulffCurveEnergy W γ ^ 2 = wulffCurveArea2 γ * (2 * (volume W).toReal))
    (hV : (volume W).toReal = wulffPolyShoelace w (wulffPolyEdgesY T) / 2)
    (hsupp : ∀ᵐ τ, τ ∈ Icc (0 : ℝ) 1 →
      wulffPolyCross (γ τ - c) (deriv γ τ) = lam * wulffSetSupportVec W (deriv γ τ))
    (hvert : ∀ᵐ τ, ∀ v ∈ wulffPolyVerts w T, γ τ = c + lam • v → deriv γ τ = 0) :
    ∀ (P : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ) (Q : List (ℝ × ℝ × ℝ)), T = P ++ t :: Q →
      ∫ τ in (0 : ℝ)..1, wctFacetSpeed γ c lam (w + wulffPolyYSum P) t τ = lam * t.2.2 := by
  subst hWdef
  have hWc : IsCompact (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) :=
    (wulffPolyVerts w T).finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hWb := hWc.isBounded
  have h0int := wct_zero_interior w T hA hy hY hγ
  have h0W := interior_subset h0int
  obtain ⟨R, hR⟩ := hWb.exists_norm_le
  have hEpos : 0 < wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ := by
    by_contra h; push_neg at h; nlinarith
  -- Step 1: every facet is traversed with total speed at most `λ y`.
  have hup : ∀ (P : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ) (Q : List (ℝ × ℝ × ℝ)), T = P ++ t :: Q →
      ∫ τ in (0 : ℝ)..1, wctFacetSpeed γ c lam (w + wulffPolyYSum P) t τ ≤ lam * t.2.2 := by
    intro P t Q hT
    obtain ⟨C, hC0, hcap⟩ := wct_cap w T hA hy hY P t Q hT
    have hg := wct_supp_pos w T hA hy hY hγ P t Q hT
    have ha : w + wulffPolyYSum P ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w T} := by
      have := (wct_vert_mem P t Q w).1
      rw [← hT] at this
      exact subset_convexHull ℝ _ this
    have hle := wct_perturb _ hWb h0int γ h1 h2 hcl (wulffPolyDir t.1) _ t.2.2 C hg hC0 hcap
      (wctFacetSpeed γ c lam (w + wulffPolyYSum P) t) (wct_speed_ii γ h1 h2 c lam hlampos _ t)
      (by
        intro ε hε hεg
        filter_upwards [hsupp, hvert] with τ hτ hv hτI
        have hid := hτ hτI
        have hne : (convexHull ℝ {u | u ∈ wulffPolyVerts w T} ∩
            {p | wulffPolyCross p (wulffPolyDir t.1) ≤
              wulffPolyCross (w + wulffPolyYSum P) (wulffPolyDir t.1) - ε}).Nonempty :=
          ⟨0, h0W, by
            show wulffPolyCross 0 _ ≤ _
            rw [show wulffPolyCross (0 : ℝ × ℝ) (wulffPolyDir t.1) = 0 by simp [wulffPolyCross]]
            linarith⟩
        unfold wctFacetSpeed
        by_cases hF : τ ∈ wctFacetTimes γ c lam (w + wulffPolyYSum P) t
        · rw [Set.indicator_of_mem hF]
          obtain ⟨hr, hu⟩ := wct_speed_facts w T hA hy hY hγ γ c lam hlampos τ hid hv P t Q hT hF
          set r := (deriv γ τ).1 * Real.cos t.1 + (deriv γ τ).2 * Real.sin t.1
          have e1 : wulffSetSupportVec (convexHull ℝ {u | u ∈ wulffPolyVerts w T} ∩
              {p | wulffPolyCross p (wulffPolyDir t.1) ≤
                wulffPolyCross (w + wulffPolyYSum P) (wulffPolyDir t.1) - ε}) (deriv γ τ) ≤
              r * (wulffPolyCross (w + wulffPolyYSum P) (wulffPolyDir t.1) - ε) := by
            rw [hu]
            apply csSup_le (hne.image _)
            rintro _ ⟨p, hp, rfl⟩
            show wulffPolyCross p (r • wulffPolyDir t.1) ≤ _
            rw [wct_cross_smul_right]
            exact mul_le_mul_of_nonneg_left hp.2 hr
          have e2 : r * wulffPolyCross (w + wulffPolyYSum P) (wulffPolyDir t.1) ≤
              wulffSetSupportVec (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) (deriv γ τ) := by
            calc r * wulffPolyCross (w + wulffPolyYSum P) (wulffPolyDir t.1)
                = wulffPolyCross (w + wulffPolyYSum P) (r • wulffPolyDir t.1) := by
                  rw [wct_cross_smul_right]
              _ = wulffPolyCross (w + wulffPolyYSum P) (deriv γ τ) := by rw [← hu]
              _ ≤ _ := wcv_le_supp hR _ ha
          linarith
        · rw [Set.indicator_of_notMem hF, mul_zero, sub_zero]
          exact wct_supp_mono inter_subset_left hWb hne _)
      hA0 hEq
    rw [hAl] at hle
    have : wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ *
        (∫ τ in (0 : ℝ)..1, wctFacetSpeed γ c lam (w + wulffPolyYSum P) t τ) ≤
        wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ * (lam * t.2.2) := by
      linarith
    exact le_of_mul_le_mul_left this hEpos
  -- Step 2: the energy is at most `∑ γᵢ ℓᵢ`.
  have hii : ∀ (P : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ) (Q : List (ℝ × ℝ × ℝ)), T = P ++ t :: Q →
      IntervalIntegrable (fun τ => wulffPolyCross (w + wulffPolyYSum P) (wulffPolyDir t.1) *
        wctFacetSpeed γ c lam (w + wulffPolyYSum P) t τ) volume 0 1 := fun P t _ _ =>
    (wct_speed_ii γ h1 h2 c lam hlampos _ t).const_mul _
  obtain ⟨hI, hIeq⟩ := wct_terms_integral
    (fun a t τ => wulffPolyCross a (wulffPolyDir t.1) * wctFacetSpeed γ c lam a t τ) T w hii
  have hcongr := wct_terms_congr
    (fun a t => ∫ τ in (0 : ℝ)..1, wulffPolyCross a (wulffPolyDir t.1) * wctFacetSpeed γ c lam a t τ)
    (fun a t => wulffPolyCross a (wulffPolyDir t.1) *
      ∫ τ in (0 : ℝ)..1, wctFacetSpeed γ c lam a t τ) T w
    (fun P t Q _ => intervalIntegral.integral_const_mul _ _)
  have hsum_le : wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ≤
      (wctTerms (fun a t => wulffPolyCross a (wulffPolyDir t.1) *
        ∫ τ in (0 : ℝ)..1, wctFacetSpeed γ c lam a t τ) w T).sum := by
    rw [← hcongr, ← hIeq]
    unfold wulffCurveEnergy
    refine intervalIntegral.integral_mono_ae_restrict zero_le_one
      (wct_supp_ii _ hWb h0W γ h1 h2) hI ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hsupp, hvert] with τ hτ hv hτI
    have hnn : ∀ x ∈ wctTerms (fun a t => wulffPolyCross a (wulffPolyDir t.1) *
        wctFacetSpeed γ c lam a t τ) w T, 0 ≤ x := by
      intro x hx
      obtain ⟨P, t, Q, hT, rfl⟩ := wct_terms_decomp _ T w x hx
      exact mul_nonneg (wct_supp_pos w T hA hy hY hγ P t Q hT).le
        (wct_speed_nonneg w T hA hy hY hγ γ c lam hlampos τ (hτ hτI) hv P t Q hT)
    obtain ⟨q, hq, hγq⟩ := hc2 τ hτI
    simp only at hγq
    rcases wct_frontier w T hA hy hY q hq with hqv | ⟨P, t, Q, hT, -, s, hs, hqe⟩
    · have hz : deriv γ τ = 0 := hv q hqv hγq.symm
      rw [hz]
      refine le_trans ?_ (List.sum_nonneg hnn)
      apply csSup_le (Set.Nonempty.image _ ⟨0, h0W⟩)
      rintro _ ⟨p, -, rfl⟩
      simp [wulffPolyCross]
    · have hF : τ ∈ wctFacetTimes γ c lam (w + wulffPolyYSum P) t :=
        ⟨s, hs, by rw [← hγq, hqe]⟩
      have hid := hτ hτI
      obtain ⟨hr, hu⟩ := wct_speed_facts w T hA hy hY hγ γ c lam hlampos τ hid hv P t Q hT hF
      have hmem := wct_terms_mem (fun a t => wulffPolyCross a (wulffPolyDir t.1) *
        wctFacetSpeed γ c lam a t τ) P t Q w
      rw [← hT] at hmem
      refine le_trans (le_of_eq ?_) (List.single_le_sum hnn _ hmem)
      simp only [wctFacetSpeed, Set.indicator_of_mem hF]
      rw [← hγq, add_sub_cancel_left, wct_cross_smul_left] at hid
      have hq' := mul_left_cancel₀ hlampos.ne' hid
      set r := (deriv γ τ).1 * Real.cos t.1 + (deriv γ τ).2 * Real.sin t.1
      rw [← hq', hu, hqe, wct_cross_smul_right, wct_cross_add_left, wct_cross_smul_left,
        wct_cross_self]
      ring
  -- Step 3: `∑ γᵢ λ yᵢ = λ·2|W| = E`.
  have hsumY : (wctTerms (fun a t => wulffPolyCross a (wulffPolyDir t.1) * (lam * t.2.2))
      w T).sum = wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ := by
    have := wct_terms_mul lam (fun a t => wulffPolyCross a (wulffPolyDir t.1) * t.2.2) T w
    rw [← wct_shoelace_terms w T hY] at this
    have e : (fun a (t : ℝ × ℝ × ℝ) => wulffPolyCross a (wulffPolyDir t.1) * (lam * t.2.2)) =
        fun a t => lam * (wulffPolyCross a (wulffPolyDir t.1) * t.2.2) := by
      funext a t; ring
    rw [e, this, hlam, hV,
      show (2 : ℝ) * (wulffPolyShoelace w (wulffPolyEdgesY T) / 2) =
        wulffPolyShoelace w (wulffPolyEdgesY T) by ring, div_mul_cancel₀ _ hW.ne']
  -- Step 4: all the facet inequalities are equalities.
  have hnn' : ∀ x ∈ wctTerms (fun a t => wulffPolyCross a (wulffPolyDir t.1) * (lam * t.2.2) -
      wulffPolyCross a (wulffPolyDir t.1) * ∫ τ in (0 : ℝ)..1, wctFacetSpeed γ c lam a t τ) w T,
      0 ≤ x := by
    intro x hx
    obtain ⟨P, t, Q, hT, rfl⟩ := wct_terms_decomp _ T w x hx
    have := mul_le_mul_of_nonneg_left (hup P t Q hT) (wct_supp_pos w T hA hy hY hγ P t Q hT).le
    show 0 ≤ wulffPolyCross (w + wulffPolyYSum P) (wulffPolyDir t.1) * (lam * t.2.2) -
      wulffPolyCross (w + wulffPolyYSum P) (wulffPolyDir t.1) *
        ∫ τ in (0 : ℝ)..1, wctFacetSpeed γ c lam (w + wulffPolyYSum P) t τ
    linarith
  have hdiff : (wctTerms (fun a t => wulffPolyCross a (wulffPolyDir t.1) * (lam * t.2.2) -
      wulffPolyCross a (wulffPolyDir t.1) * ∫ τ in (0 : ℝ)..1, wctFacetSpeed γ c lam a t τ)
        w T).sum = 0 := by
    have hge := List.sum_nonneg hnn'
    rw [wct_terms_sub, hsumY] at hge ⊢
    linarith
  intro P t Q hT
  have hmem := wct_terms_mem (fun a t => wulffPolyCross a (wulffPolyDir t.1) * (lam * t.2.2) -
      wulffPolyCross a (wulffPolyDir t.1) * ∫ τ in (0 : ℝ)..1, wctFacetSpeed γ c lam a t τ)
    P t Q w
  rw [← hT] at hmem
  have hz := List.all_zero_of_le_zero_le_of_sum_eq_zero hnn' hdiff hmem
  have hg := wct_supp_pos w T hA hy hY hγ P t Q hT
  have : wulffPolyCross (w + wulffPolyYSum P) (wulffPolyDir t.1) *
      (lam * t.2.2 - ∫ τ in (0 : ℝ)..1, wctFacetSpeed γ c lam (w + wulffPolyYSum P) t τ) = 0 := by
    rw [mul_sub]; exact hz
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith


/-! ### Part E: main theorems -/

/-- **Tangent lines support `c + λW` in the equality case (`wulff_curve_equality_support`).** Setting of SF-09.18: a
closed curve with absolutely continuous coordinates on `[0,1]`, `2A(γ) > 0` and
`E_W(γ)² ≤ 2A(γ)·2|W|`. Besides the conclusions of SF-09.18 (`conv γ = c + λW`, the curve on
`c + λ∂W`, `λ = E_W(γ)/(2|W|)`), at almost every time the tangent line supports `c + λW` at `γ(τ)`
with `c + λW` on its left: `p × γ'(τ) ≤ γ(τ) × γ'(τ)` for every `p ∈ c + λW`. -/
theorem wulff_curve_equality_support (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace w (wulffPolyEdgesY T))
    (hγ : ∀ t ∈ T, 0 < wulffSupportFn w T t.1) :
    ∀ γ : ℝ → ℝ × ℝ,
      AbsolutelyContinuousOnInterval (fun t => (γ t).1) 0 1 →
      AbsolutelyContinuousOnInterval (fun t => (γ t).2) 0 1 → γ 0 = γ 1 →
      0 < wulffCurveArea2 γ →
      wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ^ 2 ≤
        wulffCurveArea2 γ * (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal) →
      ∃ c : ℝ × ℝ,
        convexHull ℝ (γ '' Icc (0 : ℝ) 1) = (fun q => c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q) '' (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ (fun q => c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q) '' frontier (convexHull ℝ {u | u ∈ wulffPolyVerts w T})) ∧
        ∀ᵐ τ, τ ∈ Icc (0 : ℝ) 1 → ∀ q ∈ convexHull ℝ {u | u ∈ wulffPolyVerts w T},
          wulffPolyCross (c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q) (deriv γ τ) ≤ wulffPolyCross (γ τ) (deriv γ τ) := by
  intro γ h1 h2 hcl hA0 hD
  obtain ⟨W, hWdef⟩ : ∃ S : Set (ℝ × ℝ), S = convexHull ℝ {u | u ∈ wulffPolyVerts w T} :=
    ⟨_, rfl⟩
  rw [← hWdef] at hD ⊢
  obtain ⟨lam, hlam⟩ : ∃ x : ℝ, x = wulffCurveEnergy W γ / (2 * (volume W).toReal) := ⟨_, rfl⟩
  rw [← hlam]
  obtain ⟨c, hc1, hc2, hlampos, -, -, -, hsupp⟩ :=
    wct_setup w T hA hy hY hW hγ W hWdef γ h1 h2 hcl hA0 hD lam hlam
  refine ⟨c, hc1, hc2, ?_⟩
  have hWb : Bornology.IsBounded W := by
    rw [hWdef]; exact ((wulffPolyVerts w T).finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isBounded
  obtain ⟨R, hR⟩ := hWb.exists_norm_le
  filter_upwards [hsupp] with τ hτ hτI q hq
  have e := hτ hτI
  have hle := wcv_le_supp hR (deriv γ τ) hq
  have e2 : wulffPolyCross (γ τ) (deriv γ τ) =
      wulffPolyCross c (deriv γ τ) + wulffPolyCross (γ τ - c) (deriv γ τ) := by
    rw [wct_cross_sub_left]; ring
  rw [wct_cross_add_left, wct_cross_smul_left, e2, e]
  nlinarith [mul_le_mul_of_nonneg_left hle hlampos.le]

/-- **Tangent statement in the equality case (`wulff_curve_equality_tangent`).** Setting of SF-09.18, with the same
translation `c` and `λ = E_W(γ)/(2|W|)`:
* at almost every time at which the curve is in the relative interior of the facet `i` of
  `c + λW` (start vertex `c + λwᵢ`, `wᵢ = w + ∑_{k<i} yₖdₖ`, direction `dᵢ`, `yᵢ > 0`), the derivative
  is a nonnegative multiple of `dᵢ`;
* at almost every time at which the curve is at a vertex `c + λv`, the derivative is zero;
* for every facet, the speed along `dᵢ` integrated over the times in its relative interior is
  `λ yᵢ`: each facet is traversed exactly once, in the positive direction, with total length `λ`
  times the edge length of `W`. -/
theorem wulff_curve_equality_tangent (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace w (wulffPolyEdgesY T))
    (hγ : ∀ t ∈ T, 0 < wulffSupportFn w T t.1) :
    ∀ γ : ℝ → ℝ × ℝ,
      AbsolutelyContinuousOnInterval (fun t => (γ t).1) 0 1 →
      AbsolutelyContinuousOnInterval (fun t => (γ t).2) 0 1 → γ 0 = γ 1 →
      0 < wulffCurveArea2 γ →
      wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ^ 2 ≤
        wulffCurveArea2 γ * (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal) →
      ∃ c : ℝ × ℝ,
        convexHull ℝ (γ '' Icc (0 : ℝ) 1) = (fun q => c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q) '' (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ (fun q => c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q) '' frontier (convexHull ℝ {u | u ∈ wulffPolyVerts w T})) ∧
        (∀ᵐ τ, τ ∈ Icc (0 : ℝ) 1 → ∀ (P : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ)
          (Q : List (ℝ × ℝ × ℝ)), T = P ++ t :: Q → 0 < t.2.2 → ∀ s ∈ Ioo (0 : ℝ) 1,
          γ τ = c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • (w + wulffPolyYSum P + (s * t.2.2) • wulffPolyDir t.1) →
          ∃ r : ℝ, 0 ≤ r ∧ deriv γ τ = r • wulffPolyDir t.1) ∧
        (∀ᵐ τ, ∀ v ∈ wulffPolyVerts w T, γ τ = c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • v → deriv γ τ = 0) ∧
        ∀ (P : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ) (Q : List (ℝ × ℝ × ℝ)), T = P ++ t :: Q →
          ∫ τ in (0 : ℝ)..1, Set.indicator
            {τ | ∃ s ∈ Ioo (0 : ℝ) 1,
              γ τ = c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • (w + wulffPolyYSum P + (s * t.2.2) • wulffPolyDir t.1)}
            (fun τ => (deriv γ τ).1 * Real.cos t.1 + (deriv γ τ).2 * Real.sin t.1) τ =
            (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) * t.2.2 := by
  intro γ h1 h2 hcl hA0 hD
  obtain ⟨W, hWdef⟩ : ∃ S : Set (ℝ × ℝ), S = convexHull ℝ {u | u ∈ wulffPolyVerts w T} :=
    ⟨_, rfl⟩
  rw [← hWdef] at hD ⊢
  obtain ⟨lam, hlam⟩ : ∃ x : ℝ, x = wulffCurveEnergy W γ / (2 * (volume W).toReal) := ⟨_, rfl⟩
  rw [← hlam]
  obtain ⟨c, hc1, hc2, hlampos, hAl, hEq, hV, hsupp⟩ :=
    wct_setup w T hA hy hY hW hγ W hWdef γ h1 h2 hcl hA0 hD lam hlam
  have hvert : ∀ᵐ τ, ∀ v ∈ wulffPolyVerts w T, γ τ = c + lam • v → deriv γ τ = 0 := by
    have := (Filter.eventually_all_finite
      (p := fun v τ => γ τ = c + lam • v → deriv γ τ = 0)
      (wulffPolyVerts w T).finite_toSet).2 (fun v _ => wct_deriv_zero_ae γ (c + lam • v))
    filter_upwards [this] with τ hτ v hv
    exact hτ v hv
  refine ⟨c, hc1, hc2, ?_, hvert, ?_⟩
  · filter_upwards [hsupp] with τ hτ hτI P t Q hT hy0 s hs hz
    have hid := hτ hτI
    rw [hWdef] at hid
    exact wct_facet_dir w T hA hy hY hγ c (deriv γ τ) (γ τ) lam hlampos hid P t Q hT hy0 s hs hz
  · intro P t Q hT
    exact wct_lengths w T hA hy hY hW hγ W hWdef γ h1 h2 hcl hA0 c lam hlam hc2 hlampos hAl hEq
      hV hsupp hvert P t Q hT

/-- **Tangent statement in the equality case for Lipschitz curves (`wulff_curve_equality_tangent_lipschitz`).** `wulff_curve_equality_tangent` for
closed curves Lipschitz on `[0,1]` (in particular piecewise C¹ closed curves). -/
theorem wulff_curve_equality_tangent_lipschitz (w : ℝ × ℝ) (T : List (ℝ × ℝ × ℝ))
    (hA : WulffPolyAngles (T.map Prod.fst)) (hy : ∀ t ∈ T, 0 ≤ t.2.2)
    (hY : wulffPolyYSum T = 0) (hW : 0 < wulffPolyShoelace w (wulffPolyEdgesY T))
    (hγ : ∀ t ∈ T, 0 < wulffSupportFn w T t.1) :
    ∀ (γ : ℝ → ℝ × ℝ) (Kγ : NNReal), LipschitzOnWith Kγ γ (Icc 0 1) → γ 0 = γ 1 →
      0 < wulffCurveArea2 γ →
      wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ ^ 2 ≤
        wulffCurveArea2 γ * (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal) →
      ∃ c : ℝ × ℝ,
        convexHull ℝ (γ '' Icc (0 : ℝ) 1) = (fun q => c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q) '' (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ (fun q => c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • q) '' frontier (convexHull ℝ {u | u ∈ wulffPolyVerts w T})) ∧
        (∀ᵐ τ, τ ∈ Icc (0 : ℝ) 1 → ∀ (P : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ)
          (Q : List (ℝ × ℝ × ℝ)), T = P ++ t :: Q → 0 < t.2.2 → ∀ s ∈ Ioo (0 : ℝ) 1,
          γ τ = c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • (w + wulffPolyYSum P + (s * t.2.2) • wulffPolyDir t.1) →
          ∃ r : ℝ, 0 ≤ r ∧ deriv γ τ = r • wulffPolyDir t.1) ∧
        (∀ᵐ τ, ∀ v ∈ wulffPolyVerts w T, γ τ = c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • v → deriv γ τ = 0) ∧
        ∀ (P : List (ℝ × ℝ × ℝ)) (t : ℝ × ℝ × ℝ) (Q : List (ℝ × ℝ × ℝ)), T = P ++ t :: Q →
          ∫ τ in (0 : ℝ)..1, Set.indicator
            {τ | ∃ s ∈ Ioo (0 : ℝ) 1,
              γ τ = c + (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) • (w + wulffPolyYSum P + (s * t.2.2) • wulffPolyDir t.1)}
            (fun τ => (deriv γ τ).1 * Real.cos t.1 + (deriv γ τ).2 * Real.sin t.1) τ =
            (wulffCurveEnergy (convexHull ℝ {u | u ∈ wulffPolyVerts w T}) γ /
            (2 * (volume (convexHull ℝ {u | u ∈ wulffPolyVerts w T})).toReal)) * t.2.2 := by
  intro γ Kγ hlip hcl hA0 hD
  obtain ⟨h1, h2⟩ := wca_absCont_of_lipschitz hlip
  exact wulff_curve_equality_tangent w T hA hy hY hW hγ γ h1 h2 hcl hA0 hD

end Coelestis.Surface
