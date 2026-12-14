import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.IntermediateValue


/-!
# EL-01 · Fermat's principle of least time implies Snell's law (proof)

Proof of the statements in `CoelestisStatements/Electromagnetism/Fermat.lean`, under the same names
and with the same definitions.

Proof sketch:
1. `d/dx √(h² + x²) = sinAngle h x`, so `T'(x) = (n₁ sin θ₁ − n₂ sin θ₂) / c`.
2. `sinAngle h` is strictly increasing (compare squares: `x²(h² + y²) < y²(h² + x²)` for
   `|x| < |y|`, plus a sign case), so `T'` is strictly increasing and `T` is strictly convex
   (Mathlib `StrictMono.strictConvexOn_univ_of_deriv`).
3. A global minimizer has `T' = 0` (`IsLocalMin.hasDerivAt_eq_zero`); conversely if `T'(x) = 0`
   then `T' < 0` left of `x` and `T' > 0` right of it, so `T` decreases on `(−∞, x]` and increases
   on `[x, ∞)` (`strictAntiOn_of_deriv_neg`, `strictMonoOn_of_deriv_pos`).
4. `T'(0) < 0 < T'(d)`, so the intermediate value theorem gives a zero in `(0, d)`; it is unique
   because `T'` is injective. Snell's law fails for `x ≤ 0` and for `x ≥ d` by the signs of the
   sines, so every minimizer lies in `(0, d)`; the minimizer over `[0, d]` is therefore the global
   one.

Catalogue id EL-01 (propositions EL-01.1 – EL-01.7).
-/

namespace Coelestis.Electromagnetism

open Set

/-- `sinAngle h x = x / √(h² + x²)`: the sine of the angle between the normal to the interface and a
straight ray segment that crosses a vertical distance `h` and a horizontal distance `x`. -/
noncomputable def sinAngle (h x : ℝ) : ℝ := x / √(h ^ 2 + x ^ 2)

/-- The travel time of light from the source `(0, a)` in medium 1 (index `n₁`) to the crossing point
`(x, 0)` on the interface `y = 0` and on to the receiver `(d, −b)` in medium 2 (index `n₂`), with
speeds `c / n₁` and `c / n₂`:
`T(x) = n₁ √(a² + x²) / c + n₂ √(b² + (d − x)²) / c`. -/
noncomputable def opticalTime (n₁ n₂ c a b d x : ℝ) : ℝ :=
  n₁ * √(a ^ 2 + x ^ 2) / c + n₂ * √(b ^ 2 + (d - x) ^ 2) / c

private lemma leg_sq_pos {h : ℝ} (hh : 0 < h) (x : ℝ) : 0 < h ^ 2 + x ^ 2 := by positivity

private lemma leg_pos {h : ℝ} (hh : 0 < h) (x : ℝ) : 0 < √(h ^ 2 + x ^ 2) :=
  Real.sqrt_pos.2 (leg_sq_pos hh x)

private lemma hasDerivAt_leg {h : ℝ} (hh : 0 < h) (x : ℝ) :
    HasDerivAt (fun y => √(h ^ 2 + y ^ 2)) (sinAngle h x) x := by
  have h1 : HasDerivAt (fun y => h ^ 2 + y ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_id x).pow 2).const_add (h ^ 2)
  convert h1.sqrt (leg_sq_pos hh x).ne' using 1
  have := (leg_pos hh x).ne'
  unfold sinAngle; field_simp

private lemma sinAngle_strictMono {h : ℝ} (hh : 0 < h) : StrictMono (sinAngle h) := by
  intro x y hxy
  unfold sinAngle
  have hp := leg_pos hh x
  have hq := leg_pos hh y
  have hp2 := Real.sq_sqrt (leg_sq_pos hh x).le
  have hq2 := Real.sq_sqrt (leg_sq_pos hh y).le
  rw [div_lt_div_iff₀ hp hq]
  set p := √(h ^ 2 + x ^ 2)
  set q := √(h ^ 2 + y ^ 2)
  rcases le_or_gt 0 x with hx | hx
  · -- 0 ≤ x < y: compare squares
    have hy : 0 < y := lt_of_le_of_lt hx hxy
    have key : (x * q) ^ 2 < (y * p) ^ 2 := by
      have hxy2 : x ^ 2 < y ^ 2 := by nlinarith
      rw [mul_pow, mul_pow, hp2, hq2]; nlinarith [mul_lt_mul_of_pos_left hxy2 (pow_pos hh 2)]
    exact (pow_lt_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 key
  rcases le_or_gt y 0 with hy | hy
  · -- x < y ≤ 0
    have key : (-(y * p)) ^ 2 < (-(x * q)) ^ 2 := by
      have hxy2 : y ^ 2 < x ^ 2 := by nlinarith
      rw [neg_sq, neg_sq, mul_pow, mul_pow, hp2, hq2]
      nlinarith [mul_lt_mul_of_pos_left hxy2 (pow_pos hh 2)]
    have := (pow_lt_pow_iff_left₀ (by nlinarith) (by nlinarith) two_ne_zero).1 key
    linarith
  · nlinarith

private lemma sinAngle_pos {h x : ℝ} (hh : 0 < h) (hx : 0 < x) : 0 < sinAngle h x :=
  div_pos hx (leg_pos hh x)

private lemma sinAngle_nonpos {h x : ℝ} (hh : 0 < h) (hx : x ≤ 0) : sinAngle h x ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg hx (leg_pos hh x).le

private lemma continuous_sinAngle {h : ℝ} (hh : 0 < h) : Continuous (sinAngle h) := by
  unfold sinAngle
  exact continuous_id.div (by fun_prop) (fun x => (leg_pos hh x).ne')

section
variable {n₁ n₂ c a b d : ℝ}

/-- The derivative of the optical time. -/
private noncomputable def timeDeriv (n₁ n₂ c a b d x : ℝ) : ℝ :=
  n₁ / c * sinAngle a x - n₂ / c * sinAngle b (d - x)

private lemma hasDerivAt_opticalTime (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    HasDerivAt (opticalTime n₁ n₂ c a b d) (timeDeriv n₁ n₂ c a b d x) x := by
  have h1 := ((hasDerivAt_leg ha x).const_mul n₁).div_const c
  have h2 := (((hasDerivAt_leg hb (d - x)).comp x ((hasDerivAt_id x).const_sub d)).const_mul
    n₂).div_const c
  convert h1.add h2 using 1
  · rfl
  · unfold timeDeriv; simp; ring

private lemma deriv_opticalTime (ha : 0 < a) (hb : 0 < b) :
    deriv (opticalTime n₁ n₂ c a b d) = timeDeriv n₁ n₂ c a b d :=
  funext fun x => (hasDerivAt_opticalTime ha hb x).deriv

private lemma continuous_opticalTime (ha : 0 < a) (hb : 0 < b) :
    Continuous (opticalTime n₁ n₂ c a b d) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_opticalTime ha hb x).continuousAt

private lemma timeDeriv_strictMono (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hc : 0 < c) (ha : 0 < a)
    (hb : 0 < b) : StrictMono (timeDeriv n₁ n₂ c a b d) := by
  intro x y hxy
  unfold timeDeriv
  have h1 := sinAngle_strictMono ha hxy
  have h2 := sinAngle_strictMono hb (show d - y < d - x by linarith)
  have := mul_lt_mul_of_pos_left h1 (div_pos hn₁ hc)
  have := mul_lt_mul_of_pos_left h2 (div_pos hn₂ hc)
  linarith

/-- **Strict convexity.** The optical time is strictly convex in the crossing point `x` on the whole
real line (hence on `[0, d]`). -/
theorem opticalTime_strictConvexOn (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hc : 0 < c) (ha : 0 < a)
    (hb : 0 < b) : StrictConvexOn ℝ univ (opticalTime n₁ n₂ c a b d) := by
  apply StrictMono.strictConvexOn_univ_of_deriv (continuous_opticalTime ha hb)
  rw [deriv_opticalTime ha hb]
  exact timeDeriv_strictMono hn₁ hn₂ hc ha hb

private lemma timeDeriv_eq_zero_iff (hc : 0 < c) (x : ℝ) :
    timeDeriv n₁ n₂ c a b d x = 0 ↔ n₁ * sinAngle a x = n₂ * sinAngle b (d - x) := by
  unfold timeDeriv
  rw [sub_eq_zero, div_mul_eq_mul_div, div_mul_eq_mul_div, div_left_inj₀ hc.ne']

/-- **Fermat's principle gives Snell's law (global form).** A crossing point `x ∈ ℝ` minimizes the
travel time over the whole interface exactly when `n₁ sin θ₁ = n₂ sin θ₂`. -/
theorem isMinOn_univ_iff_snell (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hc : 0 < c) (ha : 0 < a)
    (hb : 0 < b) (x : ℝ) :
    IsMinOn (opticalTime n₁ n₂ c a b d) univ x ↔ n₁ * sinAngle a x = n₂ * sinAngle b (d - x) := by
  rw [← timeDeriv_eq_zero_iff hc]
  constructor
  · intro hmin
    exact (hmin.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero (hasDerivAt_opticalTime ha hb x)
  · intro h0 y _
    show opticalTime n₁ n₂ c a b d x ≤ opticalTime n₁ n₂ c a b d y
    have hmono := timeDeriv_strictMono (d := d) hn₁ hn₂ hc ha hb
    have hcont := (continuous_opticalTime (n₁ := n₁) (n₂ := n₂) (c := c) (d := d) ha hb)
    rcases lt_trichotomy y x with hyx | rfl | hxy
    · have := strictAntiOn_of_deriv_neg (convex_Iic x) hcont.continuousOn (fun z hz => by
        rw [interior_Iic] at hz
        rw [deriv_opticalTime ha hb, ← h0]; exact hmono hz) (mem_Iic.2 hyx.le) (mem_Iic.2 le_rfl) hyx
      exact this.le
    · exact le_rfl
    · have := strictMonoOn_of_deriv_pos (convex_Ici x) hcont.continuousOn (fun z hz => by
        rw [interior_Ici] at hz
        rw [deriv_opticalTime ha hb, ← h0]; exact hmono hz) (mem_Ici.2 le_rfl) (mem_Ici.2 hxy.le) hxy
      exact this.le

private theorem mem_Ioo_of_snell (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    {x : ℝ} (hsnell : n₁ * sinAngle a x = n₂ * sinAngle b (d - x)) : x ∈ Ioo 0 d := by
  constructor
  · by_contra hx
    have h1 := mul_nonpos_of_nonneg_of_nonpos hn₁.le (sinAngle_nonpos ha (not_lt.1 hx))
    have h2 := mul_pos hn₂ (sinAngle_pos hb (show 0 < d - x by linarith [not_lt.1 hx]))
    linarith
  · by_contra hx
    have h1 := mul_pos hn₁ (sinAngle_pos ha (show 0 < x by linarith [not_lt.1 hx]))
    have h2 := mul_nonpos_of_nonneg_of_nonpos hn₂.le
      (sinAngle_nonpos hb (show d - x ≤ 0 by linarith [not_lt.1 hx]))
    linarith

private theorem exists_snell (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hc : 0 < c) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) : ∃ x ∈ Ioo 0 d, timeDeriv n₁ n₂ c a b d x = 0 := by
  have hcont : Continuous (timeDeriv n₁ n₂ c a b d) := by
    unfold timeDeriv
    exact (continuous_const.mul (continuous_sinAngle ha)).sub
      (continuous_const.mul ((continuous_sinAngle hb).comp (continuous_const.sub continuous_id)))
  have h0 : timeDeriv n₁ n₂ c a b d 0 < 0 := by
    unfold timeDeriv
    have := mul_pos (div_pos hn₂ hc) (sinAngle_pos hb (show 0 < d - 0 by linarith))
    simp only [sinAngle, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      zero_div, mul_zero, zero_sub, neg_lt_zero] at this ⊢
    simpa using this
  have hd' : 0 < timeDeriv n₁ n₂ c a b d d := by
    unfold timeDeriv
    have := mul_pos (div_pos hn₁ hc) (sinAngle_pos ha hd)
    simpa [sinAngle] using this
  exact intermediate_value_Ioo hd.le hcont.continuousOn ⟨h0, hd'⟩

/-- **Unique least-time path (global form).** The travel time has exactly one minimizer on the whole
real line. -/
theorem existsUnique_isMinOn_univ (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hc : 0 < c) (ha : 0 < a)
    (hb : 0 < b) (hd : 0 < d) : ∃! x, IsMinOn (opticalTime n₁ n₂ c a b d) univ x := by
  obtain ⟨x, -, hx⟩ := exists_snell hn₁ hn₂ hc ha hb hd
  refine ⟨x, (isMinOn_univ_iff_snell hn₁ hn₂ hc ha hb x).2 ((timeDeriv_eq_zero_iff hc x).1 hx), ?_⟩
  intro y hy
  have hy0 := (timeDeriv_eq_zero_iff hc y).2 ((isMinOn_univ_iff_snell hn₁ hn₂ hc ha hb y).1 hy)
  exact (timeDeriv_strictMono hn₁ hn₂ hc ha hb).injective (hy0.trans hx.symm)

/-- **The global and the constrained minimizer agree.** A point minimizes the travel time over all of
`ℝ` exactly when it lies in `[0, d]` and minimizes it over `[0, d]`. -/
theorem isMinOn_univ_iff_isMinOn_Icc (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hc : 0 < c) (ha : 0 < a)
    (hb : 0 < b) (hd : 0 < d) (x : ℝ) :
    IsMinOn (opticalTime n₁ n₂ c a b d) univ x ↔
      x ∈ Icc 0 d ∧ IsMinOn (opticalTime n₁ n₂ c a b d) (Icc 0 d) x := by
  constructor
  · intro h
    exact ⟨Ioo_subset_Icc_self (mem_Ioo_of_snell hn₁ hn₂ ha hb hd
      ((isMinOn_univ_iff_snell hn₁ hn₂ hc ha hb x).1 h)), h.of_subset (subset_univ _)⟩
  · rintro ⟨-, h⟩
    obtain ⟨x₀, hx₀, hx₀0⟩ := exists_snell hn₁ hn₂ hc ha hb hd
    have hmin := (isMinOn_univ_iff_snell hn₁ hn₂ hc ha hb x₀).2
      ((timeDeriv_eq_zero_iff hc x₀).1 hx₀0)
    intro y _
    have h1 : opticalTime n₁ n₂ c a b d x ≤ opticalTime n₁ n₂ c a b d x₀ :=
      h (Ioo_subset_Icc_self hx₀)
    have h2 : opticalTime n₁ n₂ c a b d x₀ ≤ opticalTime n₁ n₂ c a b d y := hmin (mem_univ y)
    exact h1.trans h2

/-- **Fermat's principle gives Snell's law.** A crossing point `x ∈ [0, d]` minimizes the travel time
over `[0, d]` exactly when `n₁ sin θ₁ = n₂ sin θ₂`, with `sin θ₁ = x / √(a² + x²)` and
`sin θ₂ = (d − x) / √(b² + (d − x)²)`. -/
theorem isMinOn_Icc_iff_snell (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hc : 0 < c) (ha : 0 < a)
    (hb : 0 < b) (hd : 0 < d) {x : ℝ} (hx : x ∈ Icc 0 d) :
    IsMinOn (opticalTime n₁ n₂ c a b d) (Icc 0 d) x ↔
      n₁ * sinAngle a x = n₂ * sinAngle b (d - x) := by
  rw [← isMinOn_univ_iff_snell hn₁ hn₂ hc ha hb, isMinOn_univ_iff_isMinOn_Icc hn₁ hn₂ hc ha hb hd]
  exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩

/-- **Unique least-time path.** The travel time has exactly one minimizer on `[0, d]`. -/
theorem existsUnique_isMinOn_Icc (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hc : 0 < c) (ha : 0 < a)
    (hb : 0 < b) (hd : 0 < d) :
    ∃! x, x ∈ Icc 0 d ∧ IsMinOn (opticalTime n₁ n₂ c a b d) (Icc 0 d) x := by
  simpa only [← isMinOn_univ_iff_isMinOn_Icc hn₁ hn₂ hc ha hb hd] using
    existsUnique_isMinOn_univ hn₁ hn₂ hc ha hb hd

/-- **The minimizer is interior.** The minimizer over `[0, d]` lies strictly inside `(0, d)`. -/
theorem mem_Ioo_of_isMinOn_Icc (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hc : 0 < c) (ha : 0 < a)
    (hb : 0 < b) (hd : 0 < d) {x : ℝ} (hx : x ∈ Icc 0 d)
    (hmin : IsMinOn (opticalTime n₁ n₂ c a b d) (Icc 0 d) x) : x ∈ Ioo 0 d :=
  mem_Ioo_of_snell hn₁ hn₂ ha hb hd ((isMinOn_Icc_iff_snell hn₁ hn₂ hc ha hb hd hx).1 hmin)

end
end Coelestis.Electromagnetism
