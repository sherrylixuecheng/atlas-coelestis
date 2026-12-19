import LandauDamping.Limit.EquilibriumBridge.Embedding
import LandauDamping.Limit.PolyGevAbsorb

/-! # Quantitative comparison with the displayed analytic equilibrium norm -/

namespace LandauDamping
namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-- Uniform cost for replacing a polynomial weight at radius `mu` by the physical analytic
weight at the strictly larger radius `lam0`. -/
def analyticSobolevAbsorbConst (r mu lam0 : ℝ) : ℝ :=
  Real.exp lam0 * polyGevAbsorbConst r (lam0 - mu) 1

theorem analyticSobolevAbsorbConst_nonneg {r mu lam0 : ℝ} (hr : 0 ≤ r)
    (hgap : mu ≤ lam0) : 0 ≤ analyticSobolevAbsorbConst r mu lam0 := by
  exact mul_nonneg (Real.exp_pos _).le
    (polyGevAbsorbConst_nonneg hr (sub_nonneg.mpr hgap) zero_le_one)

/-- A lower analytic radius with exponent one dominates every fixed polynomial and every
stretched-exponential weight at a strictly smaller radius. -/
theorem sobolevGevreyWeight_zero_le_exp_norm {r mu lam0 s : ℝ} (hr : 0 ≤ r)
    (hmu : 0 ≤ mu) (hs1 : s ≤ 1) (hgap : mu < lam0)
    (η : EuclideanSpace ℝ (Fin d)) :
    sobolevGevreyWeight r mu s (0 : LatticeVec d) η ≤
      analyticSobolevAbsorbConst r mu lam0 * Real.exp (lam0 * ‖η‖) := by
  have hj1 : 1 ≤ jbr η := one_le_jbr η
  have hj0 : 0 ≤ jbr η := le_trans zero_le_one hj1
  have hsPow : jbr η ^ s ≤ jbr η ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hj1 hs1
  have hmuPow : mu * jbr η ^ s ≤ mu * jbr η :=
    mul_le_mul_of_nonneg_left (by simpa using hsPow) hmu
  have hpoly := Analysis.rpow_mul_exp_neg_le hr (sub_pos.mpr hgap) hj0
  have hlam0 : 0 ≤ lam0 := hmu.trans hgap.le
  have hjexp := exp_jbr_weight_le (lam := lam0) hlam0 η
  rw [sobolevGevreyWeight_zero_analytic] at hjexp
  rw [sobolevGevreyWeight, Background.mixedBracket_zero_eq_jbr]
  calc
    jbr η ^ r * Real.exp (mu * jbr η ^ s)
        ≤ jbr η ^ r * Real.exp (mu * jbr η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmuPow) (Real.rpow_nonneg hj0 _)
    _ = (jbr η ^ r * Real.exp (-((lam0 - mu) * jbr η))) *
          Real.exp (lam0 * jbr η) := by
      have hexp : mu * jbr η = -((lam0 - mu) * jbr η) + lam0 * jbr η := by ring
      rw [hexp, Real.exp_add]
      ring
    _ ≤ polyGevAbsorbConst r (lam0 - mu) 1 * Real.exp (lam0 * jbr η) :=
      mul_le_mul_of_nonneg_right (by simpa [polyGevAbsorbConst] using hpoly)
        (Real.exp_pos _).le
    _ ≤ polyGevAbsorbConst r (lam0 - mu) 1 *
          (Real.exp lam0 * Real.exp (lam0 * ‖η‖)) :=
      mul_le_mul_of_nonneg_left hjexp
        (polyGevAbsorbConst_nonneg hr (sub_pos.mpr hgap).le zero_le_one)
    _ = analyticSobolevAbsorbConst r mu lam0 * Real.exp (lam0 * ‖η‖) := by
      rw [analyticSobolevAbsorbConst]
      ring

/-- The scalar comparison integrated in the exact sum-of-`L²`-norms shape used by
`physicalMomentSum`.  Finiteness is carried by the physical analytic majorant. -/
theorem sqrt_integral_sobolevGevreyWeight_le {r mu lam0 s : ℝ} (hr : 0 ≤ r)
    (hmu : 0 ≤ mu) (hs1 : s ≤ 1) (hgap : mu < lam0)
    {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hint : Integrable fun η => (Real.exp (lam0 * ‖η‖) * ‖g η‖) ^ 2) :
    Real.sqrt (∫ η, (sobolevGevreyWeight r mu s (0 : LatticeVec d) η * ‖g η‖) ^ 2) ≤
      analyticSobolevAbsorbConst r mu lam0 *
        Real.sqrt (∫ η, (Real.exp (lam0 * ‖η‖) * ‖g η‖) ^ 2) := by
  let C := analyticSobolevAbsorbConst r mu lam0
  have hC : 0 ≤ C := analyticSobolevAbsorbConst_nonneg hr hgap.le
  have hmaj : Integrable fun η : EuclideanSpace ℝ (Fin d) =>
      C ^ 2 * (Real.exp (lam0 * ‖η‖) * ‖g η‖) ^ 2 := hint.const_mul _
  have hpt : ∀ η : EuclideanSpace ℝ (Fin d),
      (sobolevGevreyWeight r mu s (0 : LatticeVec d) η * ‖g η‖) ^ 2 ≤
        C ^ 2 * (Real.exp (lam0 * ‖η‖) * ‖g η‖) ^ 2 := by
    intro η
    have hw := sobolevGevreyWeight_zero_le_exp_norm (d := d) hr hmu hs1 hgap η
    have hw0 := sobolevGevreyWeight_nonneg r mu s (0 : LatticeVec d) η
    have hg0 : 0 ≤ ‖g η‖ := norm_nonneg _
    dsimp only [C]
    calc
      (sobolevGevreyWeight r mu s (0 : LatticeVec d) η * ‖g η‖) ^ 2
          ≤ ((analyticSobolevAbsorbConst r mu lam0 * Real.exp (lam0 * ‖η‖)) *
              ‖g η‖) ^ 2 := by gcongr
      _ = analyticSobolevAbsorbConst r mu lam0 ^ 2 *
          (Real.exp (lam0 * ‖η‖) * ‖g η‖) ^ 2 := by ring
  have hintLe : (∫ η, (sobolevGevreyWeight r mu s (0 : LatticeVec d) η * ‖g η‖) ^ 2) ≤
      C ^ 2 * ∫ η, (Real.exp (lam0 * ‖η‖) * ‖g η‖) ^ 2 := by
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity) hmaj
      (Filter.Eventually.of_forall hpt)
  calc
    Real.sqrt (∫ η, (sobolevGevreyWeight r mu s (0 : LatticeVec d) η * ‖g η‖) ^ 2)
        ≤ Real.sqrt (C ^ 2 * ∫ η, (Real.exp (lam0 * ‖η‖) * ‖g η‖) ^ 2) :=
      Real.sqrt_le_sqrt hintLe
    _ = C * Real.sqrt (∫ η, (Real.exp (lam0 * ‖η‖) * ‖g η‖) ^ 2) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC]

/-- A finite sum of internal zero-mode weighted norms. -/
def analyticWeightedMomentSum (N : ℕ) (r mu s : ℝ)
    (a : (Fin d → ℕ) → MixedCoeffField d d) : ℝ :=
  ∑ α ∈ multiIndexLeDeg d N, Real.sqrt (∫ η,
    (sobolevGevreyWeight r mu s (0 : LatticeVec d) η * ‖a α 0 η‖) ^ 2)

theorem analyticWeightedMomentSum_nonneg (N : ℕ) (r mu s : ℝ)
    (a : (Fin d → ℕ) → MixedCoeffField d d) :
    0 ≤ analyticWeightedMomentSum N r mu s a :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

/-- The displayed physical moment sum controls every lower finite moment range at every fixed
internal Sobolev–Gevrey weight. -/
theorem analyticWeightedMomentSum_le_physicalMomentSum {N M : ℕ} (hNM : N ≤ M)
    {r mu lam0 s : ℝ} (hr : 0 ≤ r) (hmu : 0 ≤ mu) (hs1 : s ≤ 1)
    (hgap : mu < lam0) (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hint : ∀ α ∈ multiIndexLeDeg d M, Integrable fun η =>
      (Real.exp (lam0 * ‖η‖) * ‖a α 0 η‖) ^ 2) :
    analyticWeightedMomentSum N r mu s a ≤
      analyticSobolevAbsorbConst r mu lam0 * physicalMomentSum M lam0 a := by
  let C := analyticSobolevAbsorbConst r mu lam0
  have hC : 0 ≤ C := analyticSobolevAbsorbConst_nonneg hr hgap.le
  have hsubset : multiIndexLeDeg d N ⊆ multiIndexLeDeg d M := by
    intro α hα
    exact mem_multiIndexLeDeg.mpr (le_trans (mem_multiIndexLeDeg.mp hα) hNM)
  rw [analyticWeightedMomentSum, physicalMomentSum]
  calc
    (∑ α ∈ multiIndexLeDeg d N, Real.sqrt (∫ η,
        (sobolevGevreyWeight r mu s (0 : LatticeVec d) η * ‖a α 0 η‖) ^ 2))
        ≤ ∑ α ∈ multiIndexLeDeg d N, C * Real.sqrt (∫ η,
          (Real.exp (lam0 * ‖η‖) * ‖a α 0 η‖) ^ 2) := by
      exact Finset.sum_le_sum fun α hα =>
        sqrt_integral_sobolevGevreyWeight_le hr hmu hs1 hgap
          (hint α (hsubset hα))
    _ = C * ∑ α ∈ multiIndexLeDeg d N, Real.sqrt (∫ η,
          (Real.exp (lam0 * ‖η‖) * ‖a α 0 η‖) ^ 2) := by rw [Finset.mul_sum]
    _ ≤ C * ∑ α ∈ multiIndexLeDeg d M, Real.sqrt (∫ η,
          (Real.exp (lam0 * ‖η‖) * ‖a α 0 η‖) ^ 2) := by
      gcongr

end
end Limit
end LandauDamping
