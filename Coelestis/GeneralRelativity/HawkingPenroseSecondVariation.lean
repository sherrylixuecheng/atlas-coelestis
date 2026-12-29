import Coelestis.GeneralRelativity.HawkingPenroseIndexObstruction
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# GR-45 · Second variation of proper time and the index form (scalar model)

Setting. A timelike geodesic of a two-dimensional spacetime (one transverse direction),
parametrized by proper time `t`, in Fermi coordinates `(t, x)` along it (signature `(-, +)`).
Model assumption: the metric is taken as its expansion to second order in the transverse
coordinate,

`ds² = -(1 + k(t) x²) dt² + dx²`,

where `k(t) = R_ab K^a K^b` is the tidal curvature along the tangent `K`; the Jacobi equation of
this metric along `x = 0` is `y'' + k y = 0`. The higher Fermi terms (`O(x³)` in `g_tt`, `O(x²)` in
`g_tx` and `g_xx - 1`) change the proper time of the curves below only at order `ε³`, so they do
not affect the second variation; this justification is stated here and not formalized.

Variations. For a piecewise `C¹` fixed-endpoint field `η` on `[a, c]`
(`JacobiAdmissibleVariation`, the class accepted for `hSecondVariation`) the varied curve is
`t ↦ (t, ε η(t))`, with proper time

`τ(ε) = ∫_a^c √(1 + k(t) (ε η(t))² - (ε η'(t))²) dt`   (`jacobiProperTime`).

Results.
* `jacobiProperTime_deriv_deriv`: `τ'(0) = 0` and `τ''(0) = -I(η)`, where
  `I(η) = ∫_a^c (η'² - k η²)` is the index form `jacobiIndexForm`; `τ` is differentiable on a
  neighbourhood of `0` (`jacobiProperTime_secondVariation`, by differentiation under the integral
  with a dominating constant). Also `τ(0) = c - a` and `|τ(ε) - (c - a) + ε² I / 2| ≤ C ε⁴`.
* `jacobiIndexFormNonneg_of_properTimeLocalMax`: if the geodesic segment locally maximizes proper
  time among these variations (`JacobiProperTimeLocalMax`: for each admissible `η`, `τ(ε) ≤ τ(0)`
  for all small `ε`), then `I(η) ≥ 0` for every admissible `η` (`JacobiIndexFormNonneg`).
  Proof: the `ε⁴` expansion, from `|√(1 + u) - 1 - u/2| ≤ u²/2` for `u ≥ -1`.
* `hawking_penrose_incomplete_of_compact_time_level_maximal`: GR-45.6 with the second-variation
  hypothesis `hSecondVariation` replaced by local maximality of proper time of every segment of a
  complete maximizing geodesic in this model.

Not covered: the derivation of the quadratic Fermi form from a general Lorentzian metric; curves
that are not graphs over the geodesic's proper-time parameter (nearby timelike curves can be so
reparametrized, not formalized); more than one transverse direction; null geodesics.
-/

namespace Coelestis.GeneralRelativity

open Set Filter Topology MeasureTheory
open scoped Interval


/-- Proper time on `[a, c]` of the curve `t ↦ (t, ε η(t))` in the quadratic Fermi model
`ds² = -(1 + k(t) x²) dt² + dx²`, with `η'` the derivative of `η` off its break points. -/
noncomputable def jacobiProperTime (k : ℝ → ℝ) (a c : ℝ) (η η' : ℝ → ℝ) (ε : ℝ) : ℝ :=
  ∫ t in a..c, Real.sqrt (1 + k t * (ε * η t) ^ 2 - (ε * η' t) ^ 2)

/-- The geodesic `x = 0` locally maximizes proper time on `[a, c]` among the admissible
one-parameter variations: for each admissible `η`, `τ(ε) ≤ τ(0)` for all small `ε`. -/
def JacobiProperTimeLocalMax (k : ℝ → ℝ) (a c : ℝ) : Prop :=
  ∀ η η' : ℝ → ℝ, JacobiAdmissibleVariation a c η η' →
    ∀ᶠ ε in 𝓝 (0 : ℝ), jacobiProperTime k a c η η' ε ≤ jacobiProperTime k a c η η' 0

/-- Second-order Taylor bound for the square root: `|√(1 + u) - (1 + u / 2)| ≤ u² / 2`. -/
theorem jacobi_sqrt_taylor_le {u : ℝ} (hu : -1 ≤ u) :
    |Real.sqrt (1 + u) - (1 + u / 2)| ≤ u ^ 2 / 2 := by
  have hs0 : 0 ≤ Real.sqrt (1 + u) := Real.sqrt_nonneg _
  have hss : Real.sqrt (1 + u) ^ 2 = 1 + u := Real.sq_sqrt (by linarith)
  have key : Real.sqrt (1 + u) - (1 + u / 2) = -((Real.sqrt (1 + u) - 1) ^ 2 / 2) := by
    linear_combination (1 / 2 : ℝ) * hss
  rw [key, abs_neg, abs_of_nonneg (by positivity)]
  have hu2 : u ^ 2 = (Real.sqrt (1 + u) ^ 2 - 1) ^ 2 := by rw [hss]; ring
  nlinarith [mul_nonneg (sq_nonneg (Real.sqrt (1 + u) - 1))
    (by positivity : 0 ≤ Real.sqrt (1 + u) ^ 2 + 2 * Real.sqrt (1 + u))]

/-- Elementary bounds on the integrand for `|ε| ≤ 1 / (2F + 2)` and `|y| ≤ F`. -/
theorem jacobi_quad_bounds {ε y F : ℝ} (hF : 0 ≤ F) (hy : |y| ≤ F)
    (hε : |ε| ≤ 1 / (2 * F + 2)) :
    |ε| ≤ 1 / 2 ∧ ε ^ 2 * |y| ≤ 1 / 4 ∧ 0 < 1 - ε ^ 2 * y ∧
      1 / 2 ≤ Real.sqrt (1 - ε ^ 2 * y) ∧ Real.sqrt (1 - ε ^ 2 * y) ≤ 2 := by
  have hpos : 0 < 2 * F + 2 := by linarith
  have h1 : |ε| * (2 * F + 2) ≤ 1 := by rwa [le_div_iff₀ hpos] at hε
  have hε0 := abs_nonneg ε
  have hy0 := abs_nonneg y
  have hhalf : |ε| ≤ 1 / 2 := by nlinarith
  have hεF : |ε| * F ≤ 1 / 2 := by nlinarith
  have hsq : ε ^ 2 = |ε| * |ε| := by rw [← sq_abs]; ring
  have h2 : ε ^ 2 * |y| ≤ 1 / 4 := by
    rw [hsq]
    have : |ε| * |y| ≤ |ε| * F := mul_le_mul_of_nonneg_left hy hε0
    nlinarith [mul_le_mul_of_nonneg_left this hε0]
  have h3 : ε ^ 2 * y ≤ ε ^ 2 * |y| := mul_le_mul_of_nonneg_left (le_abs_self y) (sq_nonneg ε)
  have h3' : -(ε ^ 2 * |y|) ≤ ε ^ 2 * y := by
    nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le y) (sq_nonneg ε)]
  have hq : 0 < 1 - ε ^ 2 * y := by linarith
  have hs0 : 0 ≤ Real.sqrt (1 - ε ^ 2 * y) := Real.sqrt_nonneg _
  have hss : Real.sqrt (1 - ε ^ 2 * y) ^ 2 = 1 - ε ^ 2 * y := Real.sq_sqrt hq.le
  exact ⟨hhalf, h2, hq, by nlinarith, by nlinarith⟩

/-- Derivative in `ε` of the integrand `√(1 - ε² y)`. -/
theorem jacobi_hasDerivAt_sqrt_quad {x y : ℝ} (hq : 0 < 1 - x ^ 2 * y) :
    HasDerivAt (fun ε => Real.sqrt (1 - ε ^ 2 * y))
      (-(x * y) / Real.sqrt (1 - x ^ 2 * y)) x := by
  have hlin : HasDerivAt (fun ε : ℝ => 1 - ε ^ 2 * y) (-(2 * x * y)) x := by
    have := ((hasDerivAt_pow 2 x).mul_const y).const_sub 1
    convert this using 1
    simp
  have hs := hlin.sqrt hq.ne'
  have hpos : 0 < Real.sqrt (1 - x ^ 2 * y) := Real.sqrt_pos.2 hq
  convert hs using 1
  field_simp

/-- Derivative in `ε` of `-(ε y) / √(1 - ε² y)`. -/
theorem jacobi_hasDerivAt_sqrt_quad_deriv {x y : ℝ} (hq : 0 < 1 - x ^ 2 * y) :
    HasDerivAt (fun ε => -(ε * y) / Real.sqrt (1 - ε ^ 2 * y))
      (-(y / Real.sqrt (1 - x ^ 2 * y)) - x ^ 2 * y ^ 2 / Real.sqrt (1 - x ^ 2 * y) ^ 3) x := by
  have hnum : HasDerivAt (fun ε : ℝ => -(ε * y)) (-y) x := by
    exact (hasDerivAt_mul_const y).neg
  have hpos : 0 < Real.sqrt (1 - x ^ 2 * y) := Real.sqrt_pos.2 hq
  have h := hnum.div (jacobi_hasDerivAt_sqrt_quad hq) hpos.ne'
  convert h using 1
  field_simp

/-- Bound on the first derivative of the integrand. -/
theorem jacobi_quad_deriv_bound {ε y F : ℝ} (hF : 0 ≤ F) (hy : |y| ≤ F)
    (hε : |ε| ≤ 1 / (2 * F + 2)) :
    |-(ε * y) / Real.sqrt (1 - ε ^ 2 * y)| ≤ F := by
  obtain ⟨hhalf, -, -, hs1, -⟩ := jacobi_quad_bounds hF hy hε
  have hpos : 0 < Real.sqrt (1 - ε ^ 2 * y) := by linarith
  rw [abs_div, abs_neg, abs_of_pos hpos, div_le_iff₀ hpos, abs_mul]
  have := mul_le_mul hhalf hy (abs_nonneg y) (by norm_num)
  nlinarith

/-- Bound on the second derivative of the integrand. -/
theorem jacobi_quad_deriv2_bound {ε y F : ℝ} (hF : 0 ≤ F) (hy : |y| ≤ F)
    (hε : |ε| ≤ 1 / (2 * F + 2)) :
    |-(y / Real.sqrt (1 - ε ^ 2 * y)) - ε ^ 2 * y ^ 2 / Real.sqrt (1 - ε ^ 2 * y) ^ 3|
      ≤ 4 * F := by
  obtain ⟨-, h2, -, hs1, -⟩ := jacobi_quad_bounds hF hy hε
  set s := Real.sqrt (1 - ε ^ 2 * y)
  have hpos : 0 < s := by linarith
  have hA : |y / s| ≤ 2 * F := by
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]; nlinarith [abs_nonneg y]
  have hB : |ε ^ 2 * y ^ 2 / s ^ 3| ≤ 2 * F := by
    have hs3 : 1 / 8 ≤ s ^ 3 := by
      have : (1 / 2 : ℝ) ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ (by norm_num) hs1 3
      linarith
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have hy2 : ε ^ 2 * y ^ 2 = (ε ^ 2 * |y|) * |y| := by rw [mul_assoc, ← sq, sq_abs]
    rw [hy2]
    nlinarith [mul_le_mul h2 hy (abs_nonneg y) (by norm_num), abs_nonneg y,
      mul_nonneg (sq_nonneg ε) (abs_nonneg y)]
  calc _ ≤ |-(y / s)| + |ε ^ 2 * y ^ 2 / s ^ 3| := abs_sub _ _
    _ ≤ 2 * F + 2 * F := by rw [abs_neg]; exact add_le_add hA hB
    _ = 4 * F := by ring

/-- Second-order expansion of `ε ↦ ∫ √(1 - ε² f)` for a bounded measurable `f`. -/
theorem jacobi_sqrt_integral_expansion {f : ℝ → ℝ} {a c F : ℝ} (hac : a ≤ c)
    (hfm : AEStronglyMeasurable f (volume.restrict (Ι a c))) (hF : 0 ≤ F)
    (hfF : ∀ t ∈ Ι a c, |f t| ≤ F) {ε : ℝ} (hε : |ε| ≤ 1 / (2 * F + 2)) :
    |(∫ t in a..c, Real.sqrt (1 - ε ^ 2 * f t)) - (c - a) + ε ^ 2 / 2 * ∫ t in a..c, f t|
      ≤ F ^ 2 / 2 * (c - a) * ε ^ 4 := by
  have hfi : IntervalIntegrable f volume a c :=
    IntervalIntegrable.mono_fun' (g := fun _ => F) intervalIntegrable_const hfm
      ((ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun t ht => by
        simp only [Real.norm_eq_abs]; exact hfF t ht))
  have hsm : AEStronglyMeasurable (fun t => Real.sqrt (1 - ε ^ 2 * f t))
      (volume.restrict (Ι a c)) :=
    (by fun_prop : Continuous fun y : ℝ => Real.sqrt (1 - ε ^ 2 * y)).comp_aestronglyMeasurable hfm
  have hsi : IntervalIntegrable (fun t => Real.sqrt (1 - ε ^ 2 * f t)) volume a c :=
    IntervalIntegrable.mono_fun' (g := fun _ => (2 : ℝ)) intervalIntegrable_const hsm
      ((ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun t ht => by
        simp only [Real.norm_eq_abs]
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        exact (jacobi_quad_bounds hF (hfF t ht) hε).2.2.2.2))
  have hgi : IntervalIntegrable (fun t => 1 - ε ^ 2 / 2 * f t) volume a c :=
    intervalIntegrable_const.sub (hfi.const_mul _)
  have hsplit : (∫ t in a..c, Real.sqrt (1 - ε ^ 2 * f t)) - (c - a) + ε ^ 2 / 2 * ∫ t in a..c, f t
      = ∫ t in a..c, (Real.sqrt (1 - ε ^ 2 * f t) - (1 - ε ^ 2 / 2 * f t)) := by
    rw [intervalIntegral.integral_sub hsi hgi,
      intervalIntegral.integral_sub intervalIntegrable_const (hfi.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul, mul_one]
    ring
  rw [hsplit]
  have hbound : ∀ t ∈ Ι a c, ‖Real.sqrt (1 - ε ^ 2 * f t) - (1 - ε ^ 2 / 2 * f t)‖
      ≤ F ^ 2 / 2 * ε ^ 4 := by
    intro t ht
    obtain ⟨-, h2, hq, -, -⟩ := jacobi_quad_bounds hF (hfF t ht) hε
    have hT := jacobi_sqrt_taylor_le (u := -(ε ^ 2 * f t)) (by linarith)
    rw [show 1 + -(ε ^ 2 * f t) = 1 - ε ^ 2 * f t by ring,
      show 1 + -(ε ^ 2 * f t) / 2 = 1 - ε ^ 2 / 2 * f t by ring] at hT
    rw [Real.norm_eq_abs]
    refine hT.trans ?_
    have hf2 : f t ^ 2 ≤ F ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hfF t ht) 2
    have : (-(ε ^ 2 * f t)) ^ 2 = ε ^ 4 * f t ^ 2 := by ring
    rw [this]
    nlinarith [pow_nonneg (sq_nonneg ε) 2]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hac)] at h
  exact h.trans_eq (by ring)

/-- First and second derivatives in `ε` of `ε ↦ ∫ √(1 - ε² f)` for bounded measurable `f`:
differentiable on a ball around `0`, with derivative `∫ -(ε f)/√(1 - ε² f)`, whose derivative
at `0` is `-∫ f`. -/
theorem jacobi_sqrt_integral_hasDerivAt {f : ℝ → ℝ} {a c F : ℝ}
    (hfm : AEStronglyMeasurable f (volume.restrict (Ι a c))) (hF : 0 ≤ F)
    (hfF : ∀ t ∈ Ι a c, |f t| ≤ F) :
    (∀ x ∈ Metric.ball (0 : ℝ) (1 / (2 * F + 2)),
      HasDerivAt (fun ε => ∫ t in a..c, Real.sqrt (1 - ε ^ 2 * f t))
        (∫ t in a..c, -(x * f t) / Real.sqrt (1 - x ^ 2 * f t)) x) ∧
    HasDerivAt (fun ε => ∫ t in a..c, -(ε * f t) / Real.sqrt (1 - ε ^ 2 * f t))
      (-∫ t in a..c, f t) 0 := by
  set r := 1 / (2 * F + 2)
  have hr : 0 < r := by positivity
  have hball : ∀ x ∈ Metric.ball (0 : ℝ) r, |x| ≤ r := fun x hx => by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx; exact hx.le
  have hmeas : ∀ g : ℝ → ℝ, Measurable g →
      AEStronglyMeasurable (fun t => g (f t)) (volume.restrict (Ι a c)) := fun g hg =>
    (hg.comp_aemeasurable hfm.aemeasurable).aestronglyMeasurable
  have hsq : ∀ x : ℝ, Measurable fun y : ℝ => Real.sqrt (1 - x ^ 2 * y) := fun x =>
    (by fun_prop : Continuous fun y : ℝ => Real.sqrt (1 - x ^ 2 * y)).measurable
  have hP : ∀ x, AEStronglyMeasurable (fun t => Real.sqrt (1 - x ^ 2 * f t))
      (volume.restrict (Ι a c)) := fun x => hmeas (fun y => Real.sqrt (1 - x ^ 2 * y)) (hsq x)
  have hD1 : ∀ x, AEStronglyMeasurable (fun t => -(x * f t) / Real.sqrt (1 - x ^ 2 * f t))
      (volume.restrict (Ι a c)) := fun x =>
    hmeas (fun y => -(x * y) / Real.sqrt (1 - x ^ 2 * y))
      ((measurable_id.const_mul x).neg.div (hsq x))
  have hD2 : ∀ x, AEStronglyMeasurable (fun t => -(f t / Real.sqrt (1 - x ^ 2 * f t)) -
      x ^ 2 * f t ^ 2 / Real.sqrt (1 - x ^ 2 * f t) ^ 3) (volume.restrict (Ι a c)) := fun x =>
    hmeas (fun y => -(y / Real.sqrt (1 - x ^ 2 * y)) - x ^ 2 * y ^ 2 / Real.sqrt (1 - x ^ 2 * y) ^ 3)
      ((measurable_id.div (hsq x)).neg.sub
        (((measurable_id.pow_const 2).const_mul (x ^ 2)).div ((hsq x).pow_const 3)))
  have hint : ∀ (g : ℝ → ℝ) (B : ℝ), AEStronglyMeasurable g (volume.restrict (Ι a c)) →
      (∀ t ∈ Ι a c, |g t| ≤ B) → IntervalIntegrable g volume a c := fun g B hg hgB =>
    IntervalIntegrable.mono_fun' (g := fun _ => B) intervalIntegrable_const hg
      ((ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun t ht => by
        simp only [Real.norm_eq_abs]; exact hgB t ht))
  constructor
  · intro x₀ hx₀
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun ε t => Real.sqrt (1 - ε ^ 2 * f t))
      (F' := fun ε t => -(ε * f t) / Real.sqrt (1 - ε ^ 2 * f t)) (bound := fun _ => F)
      (Metric.isOpen_ball.mem_nhds hx₀) (Eventually.of_forall hP)
      (hint _ 2 (hP x₀) fun t ht => ?_) (hD1 x₀) ?_ intervalIntegrable_const ?_).2
    · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (jacobi_quad_bounds hF (hfF t ht) (hball x₀ hx₀)).2.2.2.2
    · exact Eventually.of_forall fun t ht x hx => by
        rw [Real.norm_eq_abs]; exact jacobi_quad_deriv_bound hF (hfF t ht) (hball x hx)
    · exact Eventually.of_forall fun t ht x hx =>
        jacobi_hasDerivAt_sqrt_quad (jacobi_quad_bounds hF (hfF t ht) (hball x hx)).2.2.1
  · have h0 : (0 : ℝ) ∈ Metric.ball (0 : ℝ) r := Metric.mem_ball_self hr
    have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun ε t => -(ε * f t) / Real.sqrt (1 - ε ^ 2 * f t))
      (F' := fun ε t => -(f t / Real.sqrt (1 - ε ^ 2 * f t)) -
        ε ^ 2 * f t ^ 2 / Real.sqrt (1 - ε ^ 2 * f t) ^ 3) (bound := fun _ => 4 * F)
      (Metric.isOpen_ball.mem_nhds h0) (Eventually.of_forall hD1)
      (hint _ F (hD1 0) fun t ht => jacobi_quad_deriv_bound hF (hfF t ht) (hball 0 h0))
      (hD2 0)
      (Eventually.of_forall fun t ht x hx => by
        rw [Real.norm_eq_abs]; exact jacobi_quad_deriv2_bound hF (hfF t ht) (hball x hx))
      intervalIntegrable_const
      (Eventually.of_forall fun t ht x hx =>
        jacobi_hasDerivAt_sqrt_quad_deriv
          (jacobi_quad_bounds hF (hfF t ht) (hball x hx)).2.2.1)).2
    convert h using 1
    rw [← intervalIntegral.integral_neg]
    congr 1
    funext t
    simp


/-- The index-form integrand `η'² - k η²` of an admissible variation is a.e. strongly measurable
and bounded on `(a, c]`. -/
theorem jacobiAdmissible_integrand_bounded {k : ℝ → ℝ} (hk : Continuous k) {a c : ℝ}
    (hac : a < c) {η η' : ℝ → ℝ} (hAdm : JacobiAdmissibleVariation a c η η') :
    AEStronglyMeasurable (fun t => η' t ^ 2 - k t * η t ^ 2) (volume.restrict (Ι a c)) ∧
      ∃ F, 0 ≤ F ∧ ∀ t ∈ Ι a c, |η' t ^ 2 - k t * η t ^ 2| ≤ F := by
  obtain ⟨hcont, -, -, ⟨B, hB⟩, M, hM⟩ := hAdm
  rw [uIoc_of_le hac.le]
  have hηm : AEStronglyMeasurable η (volume.restrict (Ioc a c)) :=
    (hcont.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self
  have hη'm : AEStronglyMeasurable η' (volume.restrict (Ioc a c)) := by
    have hS : Ioc a c ⊆ (Ioo a c \ (B : Set ℝ)) ∪ ((B : Set ℝ) ∪ {c}) := by
      intro t ht
      by_cases htc : t = c
      · exact Or.inr (Or.inr htc)
      by_cases htB : t ∈ B
      · exact Or.inr (Or.inl htB)
      exact Or.inl ⟨⟨ht.1, lt_of_le_of_ne ht.2 htc⟩, htB⟩
    refine AEStronglyMeasurable.mono_set hS (aestronglyMeasurable_union_iff.2 ⟨?_, ?_⟩)
    · exact ContinuousOn.aestronglyMeasurable
        (fun t ht => (hB t ht.1 ht.2).2.continuousWithinAt)
        (measurableSet_Ioo.diff B.finite_toSet.measurableSet)
    · have h0 : volume ((B : Set ℝ) ∪ {c}) = 0 :=
        (B.finite_toSet.union (finite_singleton c)).measure_zero _
      rw [Measure.restrict_eq_zero.2 h0]
      exact aestronglyMeasurable_zero_measure _
  refine ⟨(hη'm.pow 2).sub (hk.aestronglyMeasurable.mul (hηm.pow 2)), ?_⟩
  obtain ⟨Mη, hMη⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  obtain ⟨Mk, hMk⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a c) hk.continuousOn
  have hcI : c ∈ Icc a c := ⟨hac.le, le_rfl⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM c hcI)
  have hMk0 : 0 ≤ Mk := (norm_nonneg _).trans (hMk c hcI)
  refine ⟨M ^ 2 + Mk * Mη ^ 2, by positivity, fun t ht => ?_⟩
  have htI : t ∈ Icc a c := Ioc_subset_Icc_self ht
  have h1 : |η' t ^ 2| ≤ M ^ 2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM t htI) 2
  have hk1 : |k t| ≤ Mk := by simpa [Real.norm_eq_abs] using hMk t htI
  have hη1 : |η t| ≤ Mη := by simpa [Real.norm_eq_abs] using hMη t htI
  have h2 : |k t * η t ^ 2| ≤ Mk * Mη ^ 2 := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul hk1 (pow_le_pow_left₀ (abs_nonneg _) hη1 2) (by positivity) hMk0
  calc _ ≤ |η' t ^ 2| + |k t * η t ^ 2| := abs_sub _ _
    _ ≤ _ := add_le_add h1 h2

/-- In the quadratic Fermi model the proper time is `∫ √(1 - ε² (η'² - k η²))`. -/
theorem jacobiProperTime_eq (k : ℝ → ℝ) (a c : ℝ) (η η' : ℝ → ℝ) :
    jacobiProperTime k a c η η' =
      fun ε => ∫ t in a..c, Real.sqrt (1 - ε ^ 2 * (η' t ^ 2 - k t * η t ^ 2)) := by
  funext ε
  unfold jacobiProperTime
  congr 1
  funext t
  congr 1
  ring

/-- The unvaried geodesic has proper time `c - a` (the parameter is proper time). -/
theorem jacobiProperTime_zero (k : ℝ → ℝ) (a c : ℝ) (η η' : ℝ → ℝ) :
    jacobiProperTime k a c η η' 0 = c - a := by
  simp [jacobiProperTime]

/-- Second variation of proper time (scalar model): for an admissible variation, the proper time
`τ(ε)` is differentiable near `ε = 0`, its first variation vanishes, and its derivative has
derivative `-I(η)` at `0`, where `I` is the index form. -/
theorem jacobiProperTime_secondVariation {k : ℝ → ℝ} (hk : Continuous k) {a c : ℝ}
    (hac : a < c) {η η' : ℝ → ℝ} (hAdm : JacobiAdmissibleVariation a c η η') :
    ∃ τ' : ℝ → ℝ, (∀ᶠ ε in 𝓝 (0 : ℝ), HasDerivAt (jacobiProperTime k a c η η') (τ' ε) ε) ∧
      τ' 0 = 0 ∧ HasDerivAt τ' (-jacobiIndexForm k a c η η') 0 := by
  obtain ⟨hfm, F, hF, hfF⟩ := jacobiAdmissible_integrand_bounded hk hac hAdm
  obtain ⟨h1, h2⟩ := jacobi_sqrt_integral_hasDerivAt hfm hF hfF
  refine ⟨fun x => ∫ t in a..c, -(x * (η' t ^ 2 - k t * η t ^ 2)) /
      Real.sqrt (1 - x ^ 2 * (η' t ^ 2 - k t * η t ^ 2)), ?_, by simp, h2⟩
  rw [jacobiProperTime_eq]
  exact Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by positivity)) h1

/-- Second variation formula (scalar model): the first variation of proper time vanishes,
`τ'(0) = 0`, and the second variation is minus the index form, `τ''(0) = -I(η)`. -/
theorem jacobiProperTime_deriv_deriv {k : ℝ → ℝ} (hk : Continuous k) {a c : ℝ}
    (hac : a < c) {η η' : ℝ → ℝ} (hAdm : JacobiAdmissibleVariation a c η η') :
    deriv (jacobiProperTime k a c η η') 0 = 0 ∧
      deriv (deriv (jacobiProperTime k a c η η')) 0 = -jacobiIndexForm k a c η η' := by
  obtain ⟨τ', hev, h0, h2⟩ := jacobiProperTime_secondVariation hk hac hAdm
  have heq : deriv (jacobiProperTime k a c η η') =ᶠ[𝓝 0] τ' := hev.mono fun _ h => h.deriv
  exact ⟨hev.self_of_nhds.deriv.trans h0, heq.deriv_eq.trans h2.deriv⟩

/-- Second-order expansion: `τ(ε) = (c - a) - ε² I(η) / 2 + O(ε⁴)`. -/
theorem jacobiProperTime_expansion {k : ℝ → ℝ} (hk : Continuous k) {a c : ℝ}
    (hac : a < c) {η η' : ℝ → ℝ} (hAdm : JacobiAdmissibleVariation a c η η') :
    ∃ C r : ℝ, 0 < r ∧ ∀ ε, |ε| ≤ r →
      |jacobiProperTime k a c η η' ε - (c - a) + ε ^ 2 / 2 * jacobiIndexForm k a c η η'|
        ≤ C * ε ^ 4 := by
  obtain ⟨hfm, F, hF, hfF⟩ := jacobiAdmissible_integrand_bounded hk hac hAdm
  refine ⟨F ^ 2 / 2 * (c - a), 1 / (2 * F + 2), by positivity, fun ε hε => ?_⟩
  rw [jacobiProperTime_eq]
  exact jacobi_sqrt_integral_expansion hac.le hfm hF hfF hε

/-- Local maximality of proper time among admissible variations forces the index form to be
nonnegative (second-order necessary condition). -/
theorem jacobiIndexFormNonneg_of_properTimeLocalMax {k : ℝ → ℝ} (hk : Continuous k) {a c : ℝ}
    (hac : a < c) (hMax : JacobiProperTimeLocalMax k a c) : JacobiIndexFormNonneg k a c := by
  intro η η' hAdm
  by_contra hneg
  rw [not_le] at hneg
  set I := jacobiIndexForm k a c η η' with hI
  obtain ⟨C, r, hr, hexp⟩ := jacobiProperTime_expansion hk hac hAdm
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hMax η η' hAdm)
  have hC0 : 0 ≤ |C| := abs_nonneg C
  have hγ : 0 < -I / (2 * (|C| + 1)) := div_pos (by linarith) (by positivity)
  set ε := min (δ / 2) (min r (min 1 (-I / (2 * (|C| + 1))))) with hεdef
  have hεpos : 0 < ε := lt_min (by linarith) (lt_min hr (lt_min one_pos hγ))
  have hεδ : ε < δ := (min_le_left _ _).trans_lt (by linarith)
  have hεr : ε ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεγ : ε ≤ -I / (2 * (|C| + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hle := hball (show dist ε 0 < δ by rwa [dist_zero_right, Real.norm_eq_abs,
    abs_of_pos hεpos])
  rw [jacobiProperTime_zero] at hle
  have hT := hexp ε (by rw [abs_of_pos hεpos]; exact hεr)
  have h1 : -I / 2 * ε ^ 2 ≤ |C| * ε ^ 4 := by
    have := (abs_le.1 hT).1
    nlinarith [le_abs_self C, pow_nonneg (sq_nonneg ε) 2]
  have h2 : -I / 2 ≤ |C| * ε ^ 2 := by
    have hε2 : 0 < ε ^ 2 := by positivity
    have : -I / 2 * ε ^ 2 ≤ (|C| * ε ^ 2) * ε ^ 2 := by linarith [show |C| * ε ^ 4 = (|C| * ε ^ 2) * ε ^ 2 by ring]
    exact le_of_mul_le_mul_right this hε2
  have h3 : ε ^ 2 ≤ ε := by nlinarith
  have h4 : |C| * ε ≤ |C| * (-I / (2 * (|C| + 1))) := mul_le_mul_of_nonneg_left hεγ hC0
  have h5 : |C| * (-I / (2 * (|C| + 1))) < -I / 2 := by
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 hC0]


/-- GR-45.6 with the second-variation condition derived: every segment of a complete maximizing
geodesic locally maximizes proper time among piecewise `C¹` fixed-endpoint variations in the
quadratic Fermi model, which forces the index form to be nonnegative. The causal-line extraction
`hLine` remains an explicit input. -/
theorem hawking_penrose_incomplete_of_compact_time_level_maximal {M G : Type*}
    [TopologicalSpace M] {chronological : M → M → Prop} {time : M → ℝ}
    (hTime : Continuous time) (axis : ℝ → M) (hAxis : Continuous axis)
    (hCoordinate : ∀ t, time (axis t) = t)
    (hOrdered : ∀ s t, s < t → chronological (axis s) (axis t))
    (hCompact : IsCompact (time ⁻¹' {0}))
    (complete maximizing : G → Prop) (tidal : G → ℝ → ℝ)
    (hLine : CompactTimeBottleneck chronological (time ⁻¹' {0}) → ∃ g, maximizing g)
    (hContinuous : ∀ g, complete g → Continuous (tidal g))
    (hConvergence : ∀ g, complete g → ∀ t, 0 ≤ tidal g t)
    (hGeneric : ∀ g, complete g → ∃ t, 0 < tidal g t)
    (hMaximal : ∀ g, complete g → maximizing g →
      ∀ a c, a < c → JacobiProperTimeLocalMax (tidal g) a c) :
    ∃ g, maximizing g ∧ ¬ complete g :=
  hawking_penrose_incomplete_of_compact_time_level_index hTime axis hAxis hCoordinate hOrdered
    hCompact complete maximizing tidal hLine hContinuous hConvergence hGeneric
    (fun g hComplete hMax a c hac => jacobiIndexFormNonneg_of_properTimeLocalMax
      (hContinuous g hComplete) hac (hMaximal g hComplete hMax a c hac))

end Coelestis.GeneralRelativity
