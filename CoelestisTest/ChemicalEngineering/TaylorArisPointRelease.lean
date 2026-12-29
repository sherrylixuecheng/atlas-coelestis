import Coelestis.ChemicalEngineering.TaylorArisPointRelease
import CoelestisTest.ChemicalEngineering.TaylorArisTransport
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Tests for Taylor–Aris dispersion with product and point releases (CE-12)

All witnesses use the axial heat kernel `G(t, x) = exp(-x² / (4 t)) / √(4 π t)` of round 2 with
`a = 2`, `D = 1`, `U = 0` (so `κ = 1`).

* Product release: the time-shifted kernel `c(t, x, s) = G(t + 1, x)`, continuous up to `t = 0`,
  with `c(0, x, s) = f(x) g(s)` for `f = G(1, ·)`, `g ≡ 1` and a Gaussian bound on `[0, T]`.
  Known answers: section mass `∫ f · ∫₀¹ g = 1` and variance rate `2`.
* Point release: the kernel `G(t, x)` itself, a delta at `x = 0` as `t → 0⁺`. Its moments are
  computed: `∫ G = 1`, `∫ x G = 0` (odd integrand) and `∫ x² G(t, x) dx = t ∫ x² G(1, x) dx`
  (scaling `x ↦ √t x`), which tend to `1, 0, 0`. Known answers: section mass `1` and variance
  rate `2`.

No witness with `U ≠ 0` or a nonconstant `g` is given (see the round-3 and round-4 tests).
-/

set_option autoImplicit false

open Filter Set Function MeasureTheory Real
open scoped Topology

namespace Coelestis.ChemicalEngineering

open TaylorArisTransportTest

/-- Shifting time by one preserves every hypothesis of `TaylorArisAxialSolution`. -/
private lemma pr_axial_shift {κ D : ℝ} {u : ℝ → ℝ} {c ct cx cxx cs cf : ℝ → ℝ → ℝ → ℝ}
    (h : TaylorArisAxialSolution κ D u c ct cx cxx cs cf) :
    TaylorArisAxialSolution κ D u (fun t => c (t + 1)) (fun t => ct (t + 1))
      (fun t => cx (t + 1)) (fun t => cxx (t + 1)) (fun t => cs (t + 1)) (fun t => cf (t + 1)) where
  hasDerivAt_t := fun t ht x s hs => by
    have h1 := h.hasDerivAt_t (t + 1) (by linarith) x s hs
    have h2 := h1.comp t ((hasDerivAt_id' t).add_const 1)
    simpa only [comp_def, mul_one] using h2
  hasDerivAt_x := fun t ht x s hs => h.hasDerivAt_x (t + 1) (by linarith) x s hs
  hasDerivAt_xx := fun t ht x s hs => h.hasDerivAt_xx (t + 1) (by linarith) x s hs
  hasDerivAt_s := fun t ht x s hs => h.hasDerivAt_s (t + 1) (by linarith) x s hs
  hasDerivAt_flux := fun t ht x s hs => h.hasDerivAt_flux (t + 1) (by linarith) x s hs
  cont := fun x => (h.cont x).comp
    (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1 + 1, q.2)).continuousOn
    (fun q hq => mk_mem_prod (show (0 : ℝ) < q.1 + 1 by linarith [mem_Ioi.1 hq.1]) hq.2)
  cont_t := fun x => (h.cont_t x).comp
    (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1 + 1, q.2)).continuousOn
    (fun q hq => mk_mem_prod (show (0 : ℝ) < q.1 + 1 by linarith [mem_Ioi.1 hq.1]) hq.2)
  cont_s := fun t ht x => h.cont_s (t + 1) (by linarith) x
  meas_t := fun t ht s hs => h.meas_t (t + 1) (by linarith) s hs
  meas_s := fun t ht s hs => h.meas_s (t + 1) (by linarith) s hs
  meas_flux := fun t ht s hs => h.meas_flux (t + 1) (by linarith) s hs
  pde := fun t ht x s hs => h.pde (t + 1) (by linarith) x s hs
  wall := fun t ht x => h.wall (t + 1) (by linarith) x
  envelope := fun T₁ T₂ hT₁ => by
    obtain ⟨g, hg, hb⟩ := h.envelope (T₁ + 1) (T₂ + 1) (by linarith)
    exact ⟨g, hg, fun t ht x => hb (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x⟩

/-- The time-shifted heat kernel is a product release of `f = G(1, ·)`, `g ≡ 1`. -/
private lemma pr_product_release :
    TaylorArisProductRelease (fun t => hk (t + 1)) (fun x => hk 1 x 0) (fun _ => 1) where
  initial := fun x s _ => by
    show hk (0 + 1) x s = hk 1 x 0 * 1
    rw [zero_add, mul_one]
    rfl
  integrable := Integrable.of_integral_ne_zero (by rw [hk_mass one_pos 0]; exact one_ne_zero)
  cont := fun x q hq => by
    have hq1 : 0 < q.1 + 1 := by linarith [mem_Ici.1 hq.1]
    have h4 : 4 * (q.1 + 1) ≠ 0 := by positivity
    have hl : 4 * π * (q.1 + 1) ≠ 0 := by positivity
    refine ContinuousAt.continuousWithinAt ?_
    show ContinuousAt (fun q : ℝ × ℝ =>
      exp (-x ^ 2 / (4 * (q.1 + 1)) - log (4 * π * (q.1 + 1)) / 2)) q
    fun_prop (disch := assumption)
  envelope := fun T => by
    set M := max 1 (T + 1)
    set L := log (4 * π * 1) / 2
    have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hb : 0 < 1 / (4 * M) := by positivity
    refine ⟨fun x => exp (-(1 / (4 * M)) * x ^ 2) / exp L,
      (integrable_exp_neg_mul_sq hb).div_const _, fun t ht x s _ => ?_⟩
    have ht1 : 1 ≤ t + 1 := by linarith [ht.1]
    have htM : t + 1 ≤ M := (by linarith [ht.2] : t + 1 ≤ T + 1).trans (le_max_right _ _)
    show |hk (t + 1) x s| ≤ exp (-(1 / (4 * M)) * x ^ 2) / exp L
    rw [hk, abs_of_pos (exp_pos _), ← exp_sub]
    apply exp_le_exp.2
    have h1 : x ^ 2 / (4 * M) ≤ x ^ 2 / (4 * (t + 1)) :=
      div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) (by linarith)
    have h2 : log (4 * π * 1) ≤ log (4 * π * (t + 1)) :=
      log_le_log (by positivity) (by nlinarith [pi_pos])
    have e1 : -(1 / (4 * M)) * x ^ 2 = -(x ^ 2 / (4 * M)) := by ring
    have e2 : -x ^ 2 / (4 * (t + 1)) = -(x ^ 2 / (4 * (t + 1))) := by ring
    rw [e1, e2]
    simp only [L]
    linarith

/-- Known answer: the section mass of the product release is `∫ f · ∫₀¹ g = 1 · 1`. -/
example : ∫ s in (0 : ℝ)..1, ∫ x, hk (2 + 1) x s = (∫ x, hk 1 x 0) * ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
  taylor_aris_section_mass_of_product_release (by norm_num) (pr_axial_shift witness)
    pr_product_release two_pos

/-- Known answer: the variance rate of the product release tends to `2 (D + 0) = 2`. -/
example : Tendsto (deriv fun t => (∫ s in (0 : ℝ)..1, ∫ x, x ^ 2 * hk (t + 1) x s) -
    (∫ s in (0 : ℝ)..1, ∫ x, x * hk (t + 1) x s) ^ 2) atTop (𝓝 2) := by
  have h := taylor_aris_variance_rate_of_product_release (a := 2) (D := 1) (U := 0) two_pos
    one_pos (pr_axial_shift witness) pr_product_release (by simp [hk_mass one_pos])
  convert h using 2
  norm_num

/-- Scaling of the heat kernel: `G(t, √t x) = G(1, x) / √t`. -/
private lemma pr_hk_scale {t : ℝ} (ht : 0 < t) (x s : ℝ) : hk t (√t * x) s = hk 1 x 0 / √t := by
  have hl : log (4 * π * t) = log (4 * π * 1) + log t := by
    rw [mul_one, log_mul (by positivity) ht.ne']
  have e : -(t * x ^ 2) / (4 * t) = -x ^ 2 / (4 * 1) := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    ring
  rw [hk, hk, mul_pow, sq_sqrt ht.le, ← exp_log (sqrt_pos.2 ht), log_sqrt ht.le, ← exp_sub, hl, e]
  congr 1
  ring

/-- The first moment of the heat kernel vanishes (odd integrand). -/
private lemma pr_hk_first (t s : ℝ) : ∫ x, x * hk t x s = 0 := by
  have h := Measure.integral_comp_mul_left (fun y => y * hk t y s) (-1)
  have e : ∀ x : ℝ, -1 * x * hk t (-1 * x) s = -(x * hk t x s) := fun x => by
    simp only [hk, show (-1 * x) ^ 2 = x ^ 2 by ring]
    ring
  simp only [e, MeasureTheory.integral_neg] at h
  norm_num at h
  linarith

/-- The second moment of the heat kernel scales linearly in time. -/
private lemma pr_hk_second {t : ℝ} (ht : 0 < t) (s : ℝ) :
    ∫ x, x ^ 2 * hk t x s = t * ∫ x, x ^ 2 * hk 1 x 0 := by
  have hs : 0 < √t := sqrt_pos.2 ht
  have h := Measure.integral_comp_mul_left (fun y => y ^ 2 * hk t y s) (√t)
  have e : ∀ x : ℝ, (√t * x) ^ 2 * hk t (√t * x) s = √t * (x ^ 2 * hk 1 x 0) := fun x => by
    have key : √t ^ 2 * (√t)⁻¹ = √t := by
      rw [pow_two, mul_assoc, mul_inv_cancel₀ hs.ne', mul_one]
    rw [pr_hk_scale ht, mul_pow, div_eq_mul_inv]
    linear_combination (x ^ 2 * hk 1 x 0) * key
  simp only [e, MeasureTheory.integral_const_mul, abs_of_pos (inv_pos.2 hs), smul_eq_mul] at h
  rw [eq_inv_mul_iff_mul_eq₀ hs.ne'] at h
  rw [← h, ← mul_assoc, mul_self_sqrt ht.le]

/-- The heat kernel is a point release: its section-integrated moments tend to `1, 0, 0`. -/
private lemma pr_point_release : TaylorArisPointRelease hk where
  mass := tendsto_const_nhds.congr'
    (eventually_nhdsWithin_of_forall fun t ht => by simp [hk_mass (mem_Ioi.1 ht)])
  first := tendsto_const_nhds.congr'
    (eventually_nhdsWithin_of_forall fun t _ => by simp [pr_hk_first])
  second := by
    have h : Tendsto (fun t : ℝ => t * ∫ x, x ^ 2 * hk 1 x 0) (𝓝[>] 0) (𝓝 0) := by
      have hcon : Continuous fun t : ℝ => t * ∫ x, x ^ 2 * hk 1 x 0 :=
        continuous_id.mul continuous_const
      have h0 := (hcon.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [zero_mul] at h0
    exact h.congr' (eventually_nhdsWithin_of_forall fun t ht => by
      simp [pr_hk_second (mem_Ioi.1 ht)])

/-- Known answer: the section mass of the point release is `1` at `t = 2`. -/
example : ∫ s in (0 : ℝ)..1, ∫ x, hk 2 x s = 1 :=
  taylor_aris_section_mass_of_point_release (by norm_num) witness pr_point_release two_pos

/-- Known answer: the variance rate of the point release tends to `2 (D + 0) = 2`. -/
example : Tendsto (deriv fun t => (∫ s in (0 : ℝ)..1, ∫ x, x ^ 2 * hk t x s) -
    (∫ s in (0 : ℝ)..1, ∫ x, x * hk t x s) ^ 2) atTop (𝓝 2) := by
  have h := taylor_aris_variance_rate_of_point_release (a := 2) (D := 1) (U := 0) two_pos
    one_pos witness pr_point_release
  convert h using 2
  norm_num

end Coelestis.ChemicalEngineering
