import CoelestisStatements.SoftMatter.MaierSaupeAngularMoments
import CoelestisStatements.SoftMatter.MaierSaupeCoexistence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# PS-14 · Prolate coexistence from the continuum angular integral

A uniform fourth-order exponential remainder can be integrated over the
isotropic angular measure. Its first three moments fix the quadratic and
cubic terms. A logarithm remainder estimate then resolves the singularity
in log Z(x) / x² at zero and gives its positive derivative. The prolate
coexistence theorem applies to this actual quotient. The state space is
the nonnegative uniaxial molecular field.
-/

set_option autoImplicit false
open Set Filter MeasureTheory Asymptotics
open scoped Topology

namespace Coelestis.SoftMatter

private noncomputable def p₂ (u : ℝ) : ℝ := (3 * u ^ 2 - 1) / 2

private theorem p₂_abs_le (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) : |p₂ u| ≤ 1 := by
  have hs : u ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ u + 1 by linarith [hu.1])]
  unfold p₂
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg u], by linarith⟩

private theorem maierSaupeAngularZ_pos (x : ℝ) : 0 < maierSaupeAngularZ x := by
  have h : (∫ _u in (-1 : ℝ)..1, Real.exp (-|x|) / 2) ≤ maierSaupeAngularZ x := by
    apply intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      intervalIntegrable_const
      ((show Continuous (fun u => Real.exp (x * p₂ u) / 2) by unfold p₂; fun_prop).intervalIntegrable _ _)
    intro u hu
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have ha : |x * p₂ u| ≤ |x| := by
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (p₂_abs_le u hu) (abs_nonneg x)
    exact (neg_le_neg ha).trans (neg_abs_le _)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  exact lt_of_lt_of_le (by positivity) h

private theorem maierSaupeAngularZ_continuous : Continuous maierSaupeAngularZ := by
  rw [continuous_iff_continuousAt]
  intro x
  apply intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun _ => Real.exp (|x| + 1) / 2)
  · exact Eventually.of_forall fun y =>
      (show Continuous (fun u => Real.exp (y * p₂ u) / 2) by unfold p₂; fun_prop).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1)] with y hy
    have hdist : |y - x| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hy
    have hy' : |y| ≤ |x| + 1 := by
      have h := abs_add_le (y - x) x
      rw [sub_add_cancel] at h
      linarith
    filter_upwards with u hu
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have hp := p₂_abs_le u ⟨hu.1.le, hu.2⟩
    calc
      y * p₂ u ≤ |y * p₂ u| := le_abs_self _
      _ ≤ |y| := by rw [abs_mul]; simpa using mul_le_mul_of_nonneg_left hp (abs_nonneg y)
      _ ≤ |x| + 1 := hy'
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun u _ => (by fun_prop : ContinuousAt
      (fun y => Real.exp (y * p₂ u) / 2) x)

/-- Uniform expansion of the continuum angular partition function through cubic order. -/
theorem maierSaupe_angular_cubic_bound (x : ℝ) (hx : |x| ≤ 1) :
    |maierSaupeAngularZ x - (1 + x ^ 2 / 10 + x ^ 3 / 105)| ≤ |x| ^ 4 := by
  let poly := fun u : ℝ => 1 + x * p₂ u + (x * p₂ u) ^ 2 / 2 + (x * p₂ u) ^ 3 / 6
  let rem := fun u : ℝ => (Real.exp (x * p₂ u) - poly u) / 2
  have hPoly :
      (∫ u in (-1 : ℝ)..1, poly u / 2) = 1 + x ^ 2 / 10 + x ^ 3 / 105 := by
    have h (u) : poly u / 2 = 1 / 2 + x * (p₂ u / 2) +
        (x ^ 2 / 2) * (p₂ u ^ 2 / 2) + (x ^ 3 / 6) * (p₂ u ^ 3 / 2) := by
      dsimp only [poly]
      ring
    have h1 : Continuous (fun u => (1 / 2 : ℝ) + x * (p₂ u / 2)) := by unfold p₂; fun_prop
    have h2 : Continuous (fun u => (x ^ 2 / 2) * (p₂ u ^ 2 / 2)) := by unfold p₂; fun_prop
    have h3 : Continuous (fun u => (x ^ 3 / 6) * (p₂ u ^ 3 / 2)) := by unfold p₂; fun_prop
    have hp : Continuous (fun u => x * (p₂ u / 2)) := by unfold p₂; fun_prop
    simp_rw [h]
    have h12 : Continuous (fun u => 1 / 2 + x * (p₂ u / 2) +
        (x ^ 2 / 2) * (p₂ u ^ 2 / 2)) := h1.add h2
    rw [intervalIntegral.integral_add (h12.intervalIntegrable _ _) (h3.intervalIntegrable _ _),
      intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
      intervalIntegral.integral_add intervalIntegrable_const (hp.intervalIntegrable _ _)]
    obtain ⟨hm1, hm2, hm3⟩ := maierSaupe_isotropic_moments
    change (∫ _u in (-1 : ℝ)..1, (1 / 2 : ℝ)) +
      (∫ u in (-1 : ℝ)..1, x * (p₂ u / 2)) +
      (∫ u in (-1 : ℝ)..1, (x ^ 2 / 2) * (p₂ u ^ 2 / 2)) +
      (∫ u in (-1 : ℝ)..1, (x ^ 3 / 6) * (p₂ u ^ 3 / 2)) = _
    simp only [intervalIntegral.integral_const_mul]
    rw [show (∫ u in (-1 : ℝ)..1, p₂ u / 2) = 0 from hm1,
      show (∫ u in (-1 : ℝ)..1, p₂ u ^ 2 / 2) = 1 / 5 from hm2,
      show (∫ u in (-1 : ℝ)..1, p₂ u ^ 3 / 2) = 2 / 35 from hm3]
    norm_num [intervalIntegral.integral_const, smul_eq_mul] <;> ring
  have hrem : (∫ u in (-1 : ℝ)..1, rem u) =
      maierSaupeAngularZ x - (1 + x ^ 2 / 10 + x ^ 3 / 105) := by
    have h (u) : rem u = Real.exp (x * p₂ u) / 2 - poly u / 2 := by
      dsimp only [rem]
      ring
    simp_rw [h]
    rw [intervalIntegral.integral_sub
      ((show Continuous (fun u => Real.exp (x * p₂ u) / 2) by unfold p₂; fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun u => poly u / 2) by dsimp [poly, p₂]; fun_prop).intervalIntegrable _ _),
      hPoly]
    rfl
  have hbound (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) : ‖rem u‖ ≤ |x| ^ 4 / 2 := by
    have hb : |x * p₂ u| ≤ |x| := by
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (p₂_abs_le u hu) (abs_nonneg x)
    have hs (y : ℝ) : (1 + y + y ^ 2 / 2 + y ^ 3 / 6) =
        ∑ m ∈ Finset.range 4, y ^ m / m.factorial := by
      norm_num [Finset.sum_range_succ, Nat.factorial] <;> ring
    have h' := Real.exp_bound (n := 4) (hb.trans hx) (by norm_num)
    rw [← hs] at h'
    change |(Real.exp (x * p₂ u) - (1 + x * p₂ u + (x * p₂ u) ^ 2 / 2 +
      (x * p₂ u) ^ 3 / 6)) / 2| ≤ _
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have hpow := pow_le_pow_left₀ (abs_nonneg (x * p₂ u)) hb 4
    norm_num at h'
    rw [abs_mul] at hpow
    nlinarith [abs_nonneg (Real.exp (x * p₂ u) -
      (1 + x * p₂ u + (x * p₂ u) ^ 2 / 2 + (x * p₂ u) ^ 3 / 6)),
      pow_nonneg (abs_nonneg (x * p₂ u)) 4]
  rw [← hrem, ← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans
  have hc : Continuous rem := by dsimp [rem, poly, p₂]; fun_prop
  have hb := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
    (hc.norm.intervalIntegrable _ _) (intervalIntegrable_const (c := |x| ^ 4 / 2)) hbound
  refine hb.trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Removable extension of the logarithmic partition function divided by x². -/
noncomputable def maierSaupeLogQuotient (x : ℝ) : ℝ :=
  if x = 0 then 1 / 10 else Real.log (maierSaupeAngularZ x) / x ^ 2

/-- The angular partition integral fixes the derivative at the removable singularity. -/
theorem maierSaupe_logQuotient_derivative :
    HasDerivAt maierSaupeLogQuotient (1 / 105) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hBig : (fun x => maierSaupeLogQuotient (0 + x) -
      maierSaupeLogQuotient 0 - x • (1 / 105 : ℝ)) =O[𝓝 0] (fun x => x ^ 2) := by
    apply IsBigO.of_bound 3
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    have hx' : |x| ≤ 1 / 2 := le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq] using hx)
    by_cases h0 : x = 0
    · simp [h0]
    have h2 : 0 < x ^ 2 := sq_pos_of_ne_zero h0
    let Z := maierSaupeAngularZ x
    let P : ℝ := 1 + x ^ 2 / 10 + x ^ 3 / 105
    have hp : |Z - P| ≤ |x| ^ 4 := maierSaupe_angular_cubic_bound x (hx'.trans (by norm_num))
    have hfour : |x| ^ 4 ≤ x ^ 2 / 4 := by
      have hh := pow_le_pow_left₀ (abs_nonneg x) hx' 2
      rw [sq_abs] at hh
      rw [show |x| ^ 4 = x ^ 2 * x ^ 2 by
        calc
          |x| ^ 4 = |x| ^ 2 * |x| ^ 2 := by ring
          _ = _ := by rw [sq_abs]]
      nlinarith [mul_le_mul_of_nonneg_left hh h2.le]
    have hcube : |x| ^ 3 ≤ x ^ 2 / 2 := by
      rw [pow_succ, sq_abs]
      nlinarith [mul_le_mul_of_nonneg_left hx' h2.le]
    have hz : |Z - 1| ≤ x ^ 2 := calc
      |Z - 1| ≤ |Z - P| + |P - 1| := by
        have h := abs_add_le (Z - P) (P - 1)
        convert h using 1 <;> ring
      _ ≤ _ := by
        have hP : |P - 1| ≤ x ^ 2 / 10 + |x| ^ 3 / 105 := by
          dsimp only [P]
          rw [show 1 + x ^ 2 / 10 + x ^ 3 / 105 - 1 =
            x ^ 2 / 10 + x ^ 3 / 105 by ring]
          refine (abs_add_le _ _).trans ?_
          rw [abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / 10), abs_div, abs_pow,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 105)]
        linarith [hp.trans hfour, hcube]
    have hhalf : |1 - Z| ≤ 1 / 2 := by
      rw [abs_sub_comm]
      have h := pow_le_pow_left₀ (abs_nonneg x) hx' 2
      rw [sq_abs] at h
      linarith
    have hlog := Real.abs_log_sub_add_sum_range_le
      (show |1 - Z| < 1 from hhalf.trans_lt (by norm_num)) 1
    norm_num [Finset.sum_range_succ] at hlog
    have hl : |Real.log Z - (Z - 1)| ≤ 2 * |x| ^ 4 := by
      have hh : |Real.log Z - (Z - 1)| ≤ |1 - Z| ^ 2 / (1 - |1 - Z|) := by
        rw [sq_abs]
        rwa [show Real.log Z - (Z - 1) = 1 - Z + Real.log Z by ring]
      apply hh.trans
      apply (div_le_iff₀ (by linarith : 0 < 1 - |1 - Z|)).mpr
      have hsq := pow_le_pow_left₀ (abs_nonneg (1 - Z))
        (by rwa [abs_sub_comm] : |1 - Z| ≤ x ^ 2) 2
      have hFourth : |x| ^ 4 = (x ^ 2) ^ 2 := by
        calc
          |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
          _ = _ := by rw [sq_abs]
      rw [hFourth]
      nlinarith [hsq, mul_nonneg (sq_nonneg (x ^ 2)) (sub_nonneg.mpr hhalf)]
    have htotal : |Real.log Z - (P - 1)| ≤ 3 * |x| ^ 4 := by
      have hh := abs_add_le (Real.log Z - (Z - 1)) (Z - P)
      have he : Real.log Z - (Z - 1) + (Z - P) = Real.log Z - (P - 1) := by ring
      rw [he] at hh
      linarith
    simp only [zero_add, Real.norm_eq_abs, smul_eq_mul, maierSaupeLogQuotient, if_pos rfl,
      if_neg h0, abs_of_pos h2]
    change |Real.log Z / x ^ 2 - 1 / 10 - x * (1 / 105)| ≤ 3 * x ^ 2
    rw [show Real.log Z / x ^ 2 - 1 / 10 - x * (1 / 105) =
      (Real.log Z - (P - 1)) / x ^ 2 by dsimp only [P]; field_simp [h0] <;> ring,
      abs_div, abs_of_pos h2]
    apply (div_le_iff₀ h2).mpr
    calc
      _ ≤ 3 * |x| ^ 4 := htotal
      _ = _ := by rw [show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]; ring
  exact hBig.trans_isLittleO (isLittleO_pow_id (by norm_num : 1 < (2 : ℕ)))

/-- Coexistence and a jump on the nonnegative uniaxial continuum branch. -/
theorem maierSaupe_continuum_prolate_coexistence :
    let F := fun b x : ℝ => b * x ^ 2 - Real.log (maierSaupeAngularZ x)
    ∃ b y : ℝ, 1 / 10 < b ∧ 0 < y ∧ F b 0 = 0 ∧ F b y = 0 ∧
      (∀ x, 0 ≤ x → 0 ≤ F b x) ∧
      (∀ c, b < c → ∀ x, 0 < x → 0 < F c x) ∧
      (∀ c, c < b → ∀ x ∈ Ico 0 y, F c y < F c x) := by
  have hc : Continuous maierSaupeLogQuotient := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst x
      exact maierSaupe_logQuotient_derivative.continuousAt
    have h : ContinuousAt (fun y => Real.log (maierSaupeAngularZ y) / y ^ 2) x :=
      ((Real.continuousAt_log (maierSaupeAngularZ_pos x).ne').comp
        maierSaupeAngularZ_continuous.continuousAt).div (continuousAt_id.pow 2)
          (pow_ne_zero 2 hx)
    apply h.congr
    filter_upwards [(isOpen_ne : IsOpen {y : ℝ | y ≠ 0}).mem_nhds hx] with y hy
    simp [maierSaupeLogQuotient, hy]
  apply maierSaupe_prolate_coexistence maierSaupeLogQuotient hc _ (by simp [maierSaupeLogQuotient])
    maierSaupe_logQuotient_derivative
  intro x _
  by_cases hx : x = 0
  · subst x
    norm_num [maierSaupeAngularZ, intervalIntegral.integral_const, smul_eq_mul]
  · rw [maierSaupeLogQuotient, if_neg hx, mul_div_cancel₀ _ (pow_ne_zero 2 hx)]

end Coelestis.SoftMatter
