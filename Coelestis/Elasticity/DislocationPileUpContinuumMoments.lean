import Coelestis.Elasticity.DislocationPileUpCatalanMoments
import Coelestis.Elasticity.PileUpHilbertTransform
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# EA-13 · Matching discrete pile-up moments to the continuum profile

The normalized continuum profile is √((4−x)/x)/(2π) on (0,4). Its mass is
one and its k-th moment is the k-th Catalan number. The endpoint barrier
x^k(4−x)√x√(4−x) vanishes at both ends, and integration of its derivative
gives the exact moment recurrence. The same Catalan numbers already
describe the limiting moments of the finite normalized reciprocal-force
equilibria.

Consequently every real polynomial test on the actual normalized mobile
positions converges to its integral against the continuum profile.
The statement covers polynomial tests.
-/

set_option autoImplicit false
open MeasureTheory Filter Set Polynomial
open scoped Topology Interval

namespace Coelestis.Elasticity

private lemma continuum_density_integrable :
    IntegrableOn (pileUpDensity 4) (Ioo (0 : ℝ) 4) := by
  by_contra h
  have hz : (∫ x in Ioo (0 : ℝ) 4, pileUpDensity 4 x) = 0 := integral_undef h
  rw [pileUpDensity_integral 4 (by norm_num)] at hz
  exact (show 0 < Real.pi * 4 / 2 by positivity).ne' hz

private lemma continuum_power_integrable (k : ℕ) :
    IntegrableOn (fun x => x ^ k * pileUpDensity 4 x) (Ioo (0 : ℝ) 4) := by
  have hρ : Measurable (pileUpDensity 4) := by
    unfold pileUpDensity
    fun_prop
  refine (continuum_density_integrable.const_mul (4 ^ k)).mono'
    ((measurable_id.pow_const k).mul hρ).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 4))] with x hx
  have hx₀ : 0 ≤ x := hx.1.le
  have hp : 0 ≤ pileUpDensity 4 x := Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx₀ k) hp)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx₀ hx.2.le k) hp

private noncomputable def continuumBarrier (x : ℝ) : ℝ :=
  (4 - x) * √x * √(4 - x)

private lemma continuumBarrier_eq (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 4) :
    continuumBarrier x = (4 - x) * x * pileUpDensity 4 x := by
  have hu : 0 < √x := Real.sqrt_pos.2 hx.1
  rw [continuumBarrier, pileUpDensity, Real.sqrt_div (sub_nonneg.mpr hx.2.le)]
  field_simp [hu.ne']
  rw [Real.sq_sqrt hx.1.le]
  ring

private lemma continuumBarrier_hasDerivAt (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 4) :
    HasDerivAt continuumBarrier ((2 - 2 * x) * pileUpDensity 4 x) x := by
  have hu : 0 < √x := Real.sqrt_pos.2 hx.1
  have h4 : 0 < 4 - x := sub_pos.mpr hx.2
  have hv : 0 < √(4 - x) := Real.sqrt_pos.2 h4
  have hsub : HasDerivAt (fun t : ℝ => 4 - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (4 : ℝ)
  have hroot := (Real.hasDerivAt_sqrt h4.ne').comp x hsub
  have hd := (hsub.mul (Real.hasDerivAt_sqrt hx.1.ne')).mul hroot
  refine hd.congr_deriv ?_
  change (((-1 : ℝ) * √x + (4 - x) * (1 / (2 * √x))) * √(4 - x) +
      (4 - x) * √x * ((1 / (2 * √(4 - x))) * (-1))) = _
  rw [pileUpDensity, Real.sqrt_div h4.le]
  field_simp [hu.ne', hv.ne']
  ring_nf
  simp only [Real.sq_sqrt hx.1.le, Real.sq_sqrt h4.le]
  ring

private lemma continuum_moment_barrier_hasDerivAt (k : ℕ) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 4) :
    HasDerivAt (fun u => u ^ k * continuumBarrier u)
      ((4 * (k : ℝ) + 2) * (x ^ k * pileUpDensity 4 x) -
        ((k : ℝ) + 2) * (x ^ (k + 1) * pileUpDensity 4 x)) x := by
  refine ((hasDerivAt_pow k x).mul (continuumBarrier_hasDerivAt x hx)).congr_deriv ?_
  rw [continuumBarrier_eq x hx]
  cases k with
  | zero => simp [pow_one] <;> ring
  | succ k =>
      simp only [Nat.succ_sub_one, Nat.cast_succ]
      simp only [pow_succ]
      ring

private lemma continuum_raw_moment_recurrence (k : ℕ) :
    ((k : ℝ) + 2) * (∫ x in Ioo (0 : ℝ) 4, x ^ (k + 1) * pileUpDensity 4 x) =
      (4 * (k : ℝ) + 2) * (∫ x in Ioo (0 : ℝ) 4, x ^ k * pileUpDensity 4 x) := by
  let F (x : ℝ) := x ^ k * continuumBarrier x
  let D (x : ℝ) := (4 * (k : ℝ) + 2) * (x ^ k * pileUpDensity 4 x) -
    ((k : ℝ) + 2) * (x ^ (k + 1) * pileUpDensity 4 x)
  have hF : Continuous F := by
    unfold F continuumBarrier
    exact (continuous_id.pow k).mul (((continuous_const.sub continuous_id).mul
      Real.continuous_sqrt).mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))
  have hint₁ := (continuum_power_integrable k).const_mul (4 * (k : ℝ) + 2)
  have hint₂ := (continuum_power_integrable (k + 1)).const_mul ((k : ℝ) + 2)
  have hD : IntervalIntegrable D volume 0 4 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 (hint₁.sub hint₂)
  have hFTC : (∫ x in (0 : ℝ)..4, D x) = F 4 - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hF.continuousOn
      (fun x hx => continuum_moment_barrier_hasDerivAt k x hx) hD
  rw [show F 4 - F 0 = 0 by simp [F, continuumBarrier], intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo] at hFTC
  change (∫ x in Ioo (0 : ℝ) 4, (4 * (k : ℝ) + 2) * (x ^ k * pileUpDensity 4 x) -
      ((k : ℝ) + 2) * (x ^ (k + 1) * pileUpDensity 4 x)) = 0 at hFTC
  rw [integral_sub hint₁ hint₂, integral_const_mul, integral_const_mul] at hFTC
  exact (sub_eq_zero.mp hFTC).symm

private lemma catalan_moment_ratio (k : ℕ) :
    ((k : ℝ) + 2) * (catalan (k + 1) : ℝ) =
      (4 * (k : ℝ) + 2) * (catalan k : ℝ) := by
  have h := Nat.succ_mul_centralBinom_succ k
  rw [← succ_mul_catalan_eq_centralBinom (k + 1), ← succ_mul_catalan_eq_centralBinom k] at h
  have hr : ((k : ℝ) + 1) * (((k : ℝ) + 2) * (catalan (k + 1) : ℝ)) =
      2 * (2 * (k : ℝ) + 1) * (((k : ℝ) + 1) * (catalan k : ℝ)) := by
    exact_mod_cast h
  have hd : (k : ℝ) + 1 ≠ 0 := by positivity
  apply mul_left_cancel₀ hd
  linear_combination hr

private lemma continuum_raw_moment_catalan (k : ℕ) :
    (∫ x in Ioo (0 : ℝ) 4, x ^ k * pileUpDensity 4 x) = (2 * Real.pi) * (catalan k : ℝ) := by
  induction k with
  | zero =>
      simp only [pow_zero, one_mul, catalan_zero, Nat.cast_one, mul_one]
      rw [pileUpDensity_integral 4 (by norm_num)]
      ring
  | succ k ih =>
      have h := continuum_raw_moment_recurrence k
      rw [ih] at h
      apply mul_left_cancel₀ (show (k : ℝ) + 2 ≠ 0 by positivity)
      linear_combination h - (2 * Real.pi) * catalan_moment_ratio k

/-- The normalized continuum profile has the Catalan moments. -/
theorem pileUp_continuum_moment_catalan (k : ℕ) :
    (1 / (2 * Real.pi)) * (∫ x in Ioo (0 : ℝ) 4, x ^ k * pileUpDensity 4 x) =
      (catalan k : ℝ) := by
  rw [continuum_raw_moment_catalan]
  field_simp [Real.pi_ne_zero]

/-- For each real polynomial, the empirical test of the actual normalized
finite equilibria tends to the corresponding continuum profile integral. -/
theorem discretePileUp_polynomial_test_tendsto (x : (n : ℕ) → Fin (n + 2) → ℝ)
    (A τ : ℝ) (hA : 0 < A) (hτ : 0 < τ)
    (hx : ∀ n, StrictMono (x n))
    (hbal : ∀ n (i : Fin (n + 2)), i ≠ 0 → discretePileUpDrive (x n) A τ i = 0)
    (P : ℝ[X]) :
    Tendsto (fun n => (∑ i : Fin (n + 1), P.eval (pileUpNormalizedPosition (x n) A τ i)) /
        ((n : ℝ) + 1)) atTop
      (𝓝 ((1 / (2 * Real.pi)) * ∫ u in Ioo (0 : ℝ) 4, P.eval u * pileUpDensity 4 u)) := by
  let S := Finset.range (P.natDegree + 1)
  have hfinite := tendsto_finsetSum S fun k _ =>
    (discretePileUp_moments_tendsto_catalan x A τ hA hτ hx hbal k).const_mul (P.coeff k)
  have htarget :
      (1 / (2 * Real.pi)) * (∫ u in Ioo (0 : ℝ) 4, P.eval u * pileUpDensity 4 u) =
        ∑ k ∈ S, P.coeff k * (catalan k : ℝ) := by
    have hterm (u : ℝ) : P.eval u * pileUpDensity 4 u =
        ∑ k ∈ S, P.coeff k * (u ^ k * pileUpDensity 4 u) := by
      rw [eval_eq_sum_range, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hterm]
    rw [integral_finsetSum S (fun k _ => (continuum_power_integrable k).const_mul (P.coeff k)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, ← pileUp_continuum_moment_catalan]
    ring
  rw [htarget]
  refine hfinite.congr' (Eventually.of_forall fun n => ?_)
  have ht (i : Fin (n + 1)) : P.eval (pileUpNormalizedPosition (x n) A τ i) =
      ∑ k ∈ S, P.coeff k * pileUpNormalizedPosition (x n) A τ i ^ k := eval_eq_sum_range _
  simp_rw [ht, pileUpEmpiricalMoment]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by
    rw [← Finset.sum_div, mul_div_assoc]

end Coelestis.Elasticity
