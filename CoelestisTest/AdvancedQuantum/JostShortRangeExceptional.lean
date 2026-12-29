import Coelestis.AdvancedQuantum.JostShortRangeExceptional
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option autoImplicit false

open Set Complex Filter Topology Metric
open scoped Real

namespace Coelestis.AdvancedQuantum

/-! A continuous, compactly supported real potential tuned to a zero-energy resonance. The
zero-energy regular solution is `p(r) = r - r³ + r⁴/2` on `[0, 1]` (so `p'(1) = p''(1) = 0`,
`p(1) = 1/2`), and `V = p''/p = 6(r - 1)/(1 - r² + r³/2)` on `[0, 1]`, `V = 0` beyond. Then
`φ'(0, R) = 0` for `R ≥ 1`, i.e. `F(0) = 0`, and `∫ s V φ(0, s) = -1/2`, so `F(k)/k → i/2`. -/

private noncomputable def jxtM (r : ℝ) : ℝ := max 0 (min r 1)

private noncomputable def jxtW (r : ℝ) : ℝ :=
  6 * (jxtM r - 1) / (1 - jxtM r ^ 2 + jxtM r ^ 3 / 2)

private noncomputable def jxtV (r : ℝ) : ℂ := (jxtW r : ℂ)

private noncomputable def jxtP (r : ℝ) : ℝ := r - r ^ 3 + r ^ 4 / 2

private noncomputable def jxtDP (r : ℝ) : ℝ := 1 - 3 * r ^ 2 + 2 * r ^ 3

private lemma jxt_den {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1) : 1 / 2 ≤ 1 - m ^ 2 + m ^ 3 / 2 := by
  nlinarith [sub_nonneg.mpr h1, mul_nonneg h0 (sq_nonneg (1 - m))]

private lemma jxtM_mem (r : ℝ) : 0 ≤ jxtM r ∧ jxtM r ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

private lemma jxt_contR : Continuous jxtV := by
  have hm : Continuous jxtM := continuous_const.max (continuous_id.min continuous_const)
  refine continuous_ofReal.comp (Continuous.div (continuous_const.mul (hm.sub continuous_const))
    ((continuous_const.sub (hm.pow 2)).add ((hm.pow 3).div_const 2)) fun r => ?_)
  have := jxt_den (jxtM_mem r).1 (jxtM_mem r).2
  show 1 - jxtM r ^ 2 + jxtM r ^ 3 / 2 ≠ 0
  exact ne_of_gt (lt_of_lt_of_le (by norm_num) this)

private lemma jxt_beyond {r : ℝ} (hr : 1 ≤ r) : jxtV r = 0 := by
  have hM : jxtM r = 1 := by simp [jxtM, min_eq_right hr]
  simp [jxtV, jxtW, hM]

private lemma jxt_on {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    jxtW r = 6 * (r - 1) / (1 - r ^ 2 + r ^ 3 / 2) := by
  have hM : jxtM r = r := by simp [jxtM, min_eq_left hr.2, max_eq_right hr.1]
  simp [jxtW, hM]

private lemma jxt_real : ∀ r : ℝ, 0 ≤ r → (jxtV r).im = 0 := fun r _ => Complex.ofReal_im _

/-- A continuous function vanishing on `(1, ∞)` is integrable on `(0, ∞)`. -/
private lemma jxt_int {g : ℝ → ℝ} (hg : Continuous g) (h1 : ∀ r, 1 < r → g r = 0) :
    MeasureTheory.IntegrableOn g (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine ((hg.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self).union ?_
  exact MeasureTheory.integrableOn_zero.congr_fun (fun r hr => (h1 r hr).symm) measurableSet_Ioi

private lemma jxt_int1 : MeasureTheory.IntegrableOn (fun r => r * ‖jxtV r‖) (Ioi 0) :=
  jxt_int (continuous_id.mul jxt_contR.norm) fun r hr => by simp [jxt_beyond hr.le]

private lemma jxt_int2 : MeasureTheory.IntegrableOn (fun r => r ^ 2 * ‖jxtV r‖) (Ioi 0) :=
  jxt_int ((continuous_id.pow 2).mul jxt_contR.norm) fun r hr => by simp [jxt_beyond hr.le]

private lemma jxt_hasDerivP (r : ℝ) : HasDerivAt jxtP (jxtDP r) r := by
  have h := ((hasDerivAt_id' r).sub (hasDerivAt_pow 3 r)).add ((hasDerivAt_pow 4 r).div_const 2)
  unfold jxtP jxtDP
  convert h using 1
  rw [show (3 : ℕ) - 1 = 2 from rfl, show (4 : ℕ) - 1 = 3 from rfl]
  push_cast
  ring

private lemma jxt_hasDerivDP (r : ℝ) : HasDerivAt jxtDP (-6 * r + 6 * r ^ 2) r := by
  have h := ((hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_pow 2 r).const_mul 3)).add
    ((hasDerivAt_pow 3 r).const_mul 2)
  unfold jxtDP
  convert h using 1
  rw [show (2 : ℕ) - 1 = 1 from rfl, show (3 : ℕ) - 1 = 2 from rfl]
  push_cast
  ring

/-- `V p = p''` on `[0, 1]`. -/
private lemma jxt_Vp {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (((-6 * r + 6 * r ^ 2 : ℝ)) : ℂ) = (jxtV r - (0 : ℂ) ^ 2) * (jxtP r : ℂ) := by
  have hd := jxt_den hr.1 hr.2
  have hne : 1 - r ^ 2 + r ^ 3 / 2 ≠ 0 := ne_of_gt (by linarith)
  have hreal : -6 * r + 6 * r ^ 2 = 6 * (r - 1) / (1 - r ^ 2 + r ^ 3 / 2) * jxtP r := by
    rw [show jxtP r = r * (1 - r ^ 2 + r ^ 3 / 2) by simp only [jxtP]; ring,
      div_mul_eq_mul_div, eq_div_iff hne]
    ring
  rw [jxtV, jxt_on hr, hreal]
  push_cast
  ring

/-- The zero-energy regular solution on `[0, 1]` is `p`. -/
private lemma jxt_phi {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    regularSolution 1 jxtV 0 r = (jxtP r : ℂ) := by
  have h := regularSolution_unique 1 jxtV zero_le_one jxt_contR.continuousOn 0
    (fun r => (jxtP r : ℂ)) (fun r => (jxtDP r : ℂ)) (by simp [jxtP]) (by simp [jxtDP])
    (fun r _ => (jxt_hasDerivP r).ofReal_comp.hasDerivWithinAt)
    (fun r hr => ((jxt_hasDerivDP r).ofReal_comp.hasDerivWithinAt).congr_deriv (jxt_Vp hr))
  exact (h r hr).1.symm

/-- `F(0) = 0`: a zero-energy resonance. -/
private lemma jxt_F0 : jostFunctionInf jxtV 0 = 0 := by
  have hF : ∀ R : ℝ, 1 ≤ R → jostFunction R jxtV 0 = 0 := by
    intro R hR
    have hR0 : (0 : ℝ) ≤ R := zero_le_one.trans hR
    have hc : Continuous (regularSolution R jxtV 0) := continuous_iff_continuousAt.mpr fun r =>
      (regularSolution_hasDerivAt R jxtV hR0 jxt_contR.continuousOn 0 r).1.continuousAt
    have hgc : Continuous fun s : ℝ => exp (I * 0 * s) * jxtV s * regularSolution R jxtV 0 s :=
      ((by fun_prop : Continuous fun s : ℝ => exp (I * 0 * s)).mul jxt_contR).mul hc
    rw [jostFunction_eq_neg_one_sub_integral R jxtV hR0 jxt_contR.continuousOn 0,
      ← intervalIntegral.integral_add_adjacent_intervals (hgc.intervalIntegrable 0 1)
        (hgc.intervalIntegrable 1 R)]
    have h2 : (∫ s in (1 : ℝ)..R, exp (I * 0 * s) * jxtV s * regularSolution R jxtV 0 s) = 0 := by
      rw [← intervalIntegral.integral_zero (a := (1 : ℝ)) (b := R) (μ := MeasureTheory.volume)]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hR] at hs
      simp [jxt_beyond hs.1]
    have h1 : (∫ s in (0 : ℝ)..1, exp (I * 0 * s) * jxtV s * regularSolution R jxtV 0 s) =
        ∫ s in (0 : ℝ)..1, (((-6 * s + 6 * s ^ 2 : ℝ)) : ℂ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le zero_le_one] at hs
      rw [← (regularSolution_eq_of_le jxtV zero_le_one hR jxt_contR.continuousOn 0 hs).1,
        jxt_phi hs, jxt_Vp hs]
      simp
    have h3 : (∫ s in (0 : ℝ)..1, (((-6 * s + 6 * s ^ 2 : ℝ)) : ℂ)) = -1 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ => (jxtDP s : ℂ)) (fun s _ => (jxt_hasDerivDP s).ofReal_comp)
        ((by fun_prop : Continuous fun s : ℝ => (((-6 * s + 6 * s ^ 2 : ℝ)) : ℂ)).intervalIntegrable
          0 1)]
      simp [jxtDP]
      norm_num
    rw [h1, h2, h3]
    ring
  have hT : Tendsto (fun R : ℝ => jostFunction R jxtV 0) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun R hR => (hF R hR).symm⟩)
  exact hT.limUnder_eq

/-- `∫₀^∞ s V(s) φ(0, s) ds = -1/2` for this potential. -/
private lemma jxt_moment :
    (∫ s in Ioi (0 : ℝ), (s : ℂ) * jxtV s * regularSolution s jxtV 0 s) = -1 / 2 := by
  rw [MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0) (fun x hx => by
      have hx1 : 1 < x := not_le.mp fun h => hx.2 ⟨hx.1, h⟩
      simp [jxt_beyond hx1.le]), ← intervalIntegral.integral_of_le zero_le_one]
  have h1 : (∫ s in (0 : ℝ)..1, (s : ℂ) * jxtV s * regularSolution s jxtV 0 s) =
      ∫ s in (0 : ℝ)..1, (((s * (-6 * s + 6 * s ^ 2) : ℝ)) : ℂ) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    rw [(regularSolution_eq_of_le jxtV hs.1 hs.2 jxt_contR.continuousOn 0 ⟨hs.1, le_rfl⟩).1,
      jxt_phi hs]
    have := jxt_Vp hs
    push_cast at this ⊢
    rw [this]
    ring
  have hA : ∀ s : ℝ, HasDerivAt (fun s : ℝ => -2 * s ^ 3 + 3 * s ^ 4 / 2)
      (s * (-6 * s + 6 * s ^ 2)) s := by
    intro s
    have h := ((hasDerivAt_pow 3 s).const_mul (-2)).add
      (((hasDerivAt_pow 4 s).const_mul 3).div_const 2)
    convert h using 1
    rw [show (3 : ℕ) - 1 = 2 from rfl, show (4 : ℕ) - 1 = 3 from rfl]
    push_cast
    ring
  rw [h1, intervalIntegral.integral_ofReal, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hA s) ((by fun_prop : Continuous fun s : ℝ =>
      s * (-6 * s + 6 * s ^ 2)).intervalIntegrable 0 1)]
  push_cast
  norm_num

/-- Known answer: for this potential `F(k)/k → i/2` as `k → 0` in the closed upper half-plane. -/
example : Tendsto (fun k => jostFunctionInf jxtV k / k)
    (𝓝[{k : ℂ | 0 ≤ k.im} \ {0}] 0) (𝓝 (I / 2)) := by
  have h := jostFunctionInf_threshold_slope_shortRange jxtV jxt_contR.continuousOn jxt_int1 jxt_int2
  rw [jxt_moment, show -I * (-1 / 2 : ℂ) = I / 2 by ring] at h
  exact h.congr fun k => by rw [jxt_F0, sub_zero]

/-- The exceptional hypotheses hold together: the threshold moment is nonzero, `F(k) ~ c k` with
`c ≠ 0`, and the zeros in the closed upper half-plane are finite. -/
example : (∫ s in Ioi (0 : ℝ), (s : ℂ) * jxtV s * regularSolution s jxtV 0 s) ≠ 0 ∧
    Set.Finite {k : ℂ | 0 ≤ k.im ∧ jostFunctionInf jxtV k = 0} :=
  ⟨jostFunctionInf_threshold_moment_ne_zero_shortRange jxtV jxt_contR.continuousOn jxt_int1
      jxt_int2 jxt_F0,
    jostFunctionInf_zeros_finite_moment2 jxtV jxt_contR.continuousOn jxt_int1 jxt_int2 jxt_real⟩

/-- Witness for the exceptional Levinson theorem: a continuous argument exists, has limits, and
its total change is `π (N + 1/2) ≥ π/2`. -/
example : ∃ θ : ℝ → ℝ, ∃ θ₀ θ₁ : ℝ, ContinuousOn θ (Ioi 0) ∧ Tendsto θ (𝓝[>] 0) (𝓝 θ₀) ∧
    Tendsto θ atTop (𝓝 θ₁) ∧
    θ₁ - θ₀ = π * ((Set.ncard {k : ℂ | 0 < k.im ∧ jostFunctionInf jxtV k = 0} : ℝ) + 1 / 2) ∧
    π / 2 ≤ θ₁ - θ₀ := by
  obtain ⟨θ, hθc, hθ⟩ := jostFunctionInf_continuous_arg_exists_shortRange jxtV
    jxt_contR.continuousOn jxt_int1 jxt_real
  obtain ⟨θ₀, θ₁, h0, h1, h2⟩ := jostFunctionInf_levinson_exceptional_moment2 jxtV
    jxt_contR.continuousOn jxt_int1 jxt_int2 jxt_real jxt_F0 θ hθc hθ
  refine ⟨θ, θ₀, θ₁, hθc, h0, h1, h2, ?_⟩
  rw [h2]
  have : (0 : ℝ) ≤ Set.ncard {k : ℂ | 0 < k.im ∧ jostFunctionInf jxtV k = 0} := by positivity
  nlinarith [Real.pi_pos]

end Coelestis.AdvancedQuantum
