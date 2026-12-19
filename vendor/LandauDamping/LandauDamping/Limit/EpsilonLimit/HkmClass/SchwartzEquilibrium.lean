import LandauDamping.Limit.EquilibriumBridge.SchwartzHigherMoments
import LandauDamping.Limit.EpsilonLimit.HkmClass.ClassOn

/-!
# Polynomial equilibrium data from a Schwartz moment family

The public Schwartz equilibrium supplies every finite polynomially weighted fibre estimate needed
by the low-order horizon class.  The proof spends part of its positive analytic radius to absorb
the requested polynomial weight.  Source implementation; Lean validation deferred.
-/

namespace LandauDamping
namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff ENNReal

noncomputable section
variable {d : ℕ}

/-- The zeroth Schwartz equilibrium fibre has every finite differentiability order required by a
horizon class. -/
theorem AnalyticMomentDatum.contDiff_f0_zero_fibre_of_nat
    {q : ℕ} {lam0 : ℝ} {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (D : AnalyticMomentDatum q lam0 f0) (n : ℕ) (k : LatticeVec d) :
    ContDiff ℝ (n : WithTop ℕ∞) (fun z : X d => f0 0 k (xToEuclidean z)) := by
  by_cases hk : k = 0
  · subst hk
    exact CoordSobolev.contDiff_nat_of_infty D.contDiffX n
  · have hz : (fun z : X d => f0 0 k (xToEuclidean z)) = fun _ => 0 := by
      funext z
      exact D.hhom 0 k hk (xToEuclidean z)
    rw [hz]
    exact contDiff_const

/-- Every retained Schwartz equilibrium moment is square-integrable on each spatial mode after
multiplication by an arbitrary nonnegative polynomial Sobolev weight. -/
theorem AnalyticMomentDatum.integrable_polynomial_fibre_sq
    {q : ℕ} {lam0 r : ℝ} {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (D : AnalyticMomentDatum q lam0 f0) (hlam0 : 0 < lam0) (hr : 0 ≤ r)
    {alpha : Fin d → ℕ} (halpha : alpha ∈ multiIndexLeDeg d (q + 1))
    (k : LatticeVec d) :
    Integrable (fun xi : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight r 0 0 k xi * ‖f0 alpha k xi‖) ^ 2) := by
  by_cases hk : k = 0
  · subst hk
    let K : ℝ := (r / lam0) ^ r * Real.exp (-r)
    have hK : 0 ≤ K := by
      exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
    have hgain : ∀ xi : EuclideanSpace ℝ (Fin d),
        jbr xi ^ r * Real.exp (-(lam0 * jbr xi)) ≤ K := by
      intro xi
      simpa only [K, div_eq_mul_inv, inv_one, mul_one, Real.rpow_one] using
        (Analysis.rpow_mul_exp_neg_rpow_le (p := r) (lam := lam0) (s := (1 : ℝ))
          (u := jbr xi) hr hlam0 zero_lt_one (jbr_pos xi).le)
    have hmeas : AEStronglyMeasurable (fun xi : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight r 0 0 (0 : LatticeVec d) xi * ‖f0 alpha 0 xi‖) ^ 2)
        volume :=
      (((measurable_sobolevGevreyWeight r 0 0 0).aestronglyMeasurable.mul
        (D.continuousMoment alpha).aestronglyMeasurable.norm).pow 2)
    refine ((D.hL2analytic hlam0.le halpha).const_mul (K ^ 2)).mono' hmeas ?_
    filter_upwards with xi
    have hexp : (0 : ℝ) < Real.exp (lam0 * jbr xi) := Real.exp_pos _
    have hw : sobolevGevreyWeight r 0 0 (0 : LatticeVec d) xi
        ≤ K * sobolevGevreyWeight 0 lam0 1 (0 : LatticeVec d) xi := by
      simp only [sobolevGevreyWeight, mixedBracket_zero_mode, Real.rpow_zero, zero_mul,
        Real.exp_zero, mul_one, one_mul, Real.rpow_one]
      rw [← div_le_iff₀ hexp]
      calc jbr xi ^ r / Real.exp (lam0 * jbr xi)
          = jbr xi ^ r * Real.exp (-(lam0 * jbr xi)) := by
            rw [Real.exp_neg, div_eq_mul_inv]
        _ ≤ K := hgain xi
    have hn : 0 ≤ ‖f0 alpha 0 xi‖ := norm_nonneg _
    have hbase : 0 ≤ sobolevGevreyWeight r 0 0 (0 : LatticeVec d) xi * ‖f0 alpha 0 xi‖ :=
      mul_nonneg (sobolevGevreyWeight_pos _ _ _ _ _).le hn
    have hstep : sobolevGevreyWeight r 0 0 (0 : LatticeVec d) xi * ‖f0 alpha 0 xi‖
        ≤ K * (sobolevGevreyWeight 0 lam0 1 (0 : LatticeVec d) xi * ‖f0 alpha 0 xi‖) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hw hn
    rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hbase]
    calc
      (sobolevGevreyWeight r 0 0 (0 : LatticeVec d) xi * ‖f0 alpha 0 xi‖) ^ 2
          ≤ (K * (sobolevGevreyWeight 0 lam0 1 (0 : LatticeVec d) xi
            * ‖f0 alpha 0 xi‖)) ^ 2 := pow_le_pow_left₀ hbase hstep 2
      _ = K ^ 2 * (sobolevGevreyWeight 0 lam0 1 (0 : LatticeVec d) xi
            * ‖f0 alpha 0 xi‖) ^ 2 := by ring
  · have hz : (fun xi : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight r 0 0 k xi * ‖f0 alpha k xi‖) ^ 2) = fun _ => 0 := by
      funext xi
      rw [D.hhom alpha k hk xi, norm_zero, mul_zero, zero_pow (by norm_num)]
    rw [hz]
    exact integrable_zero _ _ _

/-- The corresponding mixed coefficient square is finite. Spatial homogeneity collapses the
lattice `tsum` to the zero mode, whose `lintegral` is finite by the preceding Bochner-integrability
statement. -/
theorem AnalyticMomentDatum.weightedCoeffSq_polynomial_ne_top
    {q : ℕ} {lam0 r : ℝ} {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (D : AnalyticMomentDatum q lam0 f0) (hlam0 : 0 < lam0) (hr : 0 ≤ r)
    {alpha : Fin d → ℕ} (halpha : alpha ∈ multiIndexLeDeg d (q + 1)) :
    weightedCoeffSq (sobolevWeight r) (mixedCoeffUncurry (f0 alpha)) ≠ ⊤ := by
  rw [weightedCoeffSq_eq_tsum_lintegral]
  rw [tsum_eq_single (0 : LatticeVec d)]
  · have hint := D.integrable_polynomial_fibre_sq hlam0 hr halpha (0 : LatticeVec d)
    have hfinite : ∫⁻ xi : EuclideanSpace ℝ (Fin d),
        ‖(sobolevGevreyWeight r 0 0 (0 : LatticeVec d) xi * ‖f0 alpha 0 xi‖) ^ 2‖ₑ ≠ ⊤ :=
      ne_of_lt hint.hasFiniteIntegral
    have heq : ∀ xi : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (sobolevWeight r (0 : LatticeVec d) xi) ^ 2 *
            ‖f0 alpha 0 xi‖ₑ ^ 2
          = ‖(sobolevGevreyWeight r 0 0 (0 : LatticeVec d) xi * ‖f0 alpha 0 xi‖) ^ 2‖ₑ := by
      intro xi
      have hw : (0 : ℝ) ≤ sobolevWeight r (0 : LatticeVec d) xi :=
        (sobolevWeight_pos r _ xi).le
      have hg : sobolevGevreyWeight r 0 0 (0 : LatticeVec d) xi
          = sobolevWeight r (0 : LatticeVec d) xi := sobolevGevreyWeight_zero_zero r 0 xi
      rw [hg, Real.enorm_eq_ofReal (sq_nonneg _),
        ENNReal.ofReal_pow (mul_nonneg hw (norm_nonneg _)), ENNReal.ofReal_mul hw,
        mul_pow, ← ofReal_norm_eq_enorm]
    rw [lintegral_congr heq]
    exact hfinite
  · intro k hk
    have hk0 : k ≠ (0 : LatticeVec d) := by simpa [eq_comm] using hk
    simp [D.hhom alpha k hk0]


end
end Limit
end LandauDamping
