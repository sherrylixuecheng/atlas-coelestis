import Coelestis.SoftMatter.MaierSaupeSignedDensities
import Coelestis.SoftMatter.MaierSaupeIsotropicSpinodal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# PS-14 · Energy descent of the signed uniaxial Gibbs field iteration

Update a scalar molecular field to the quadrupolar moment of its
continuous angular Gibbs density divided by twice the inverse coupling.
For positive inverse coupling the signed variational inequalities give
a free-energy decrease of at least the squared update times that
coupling. A global free-energy lower bound gives a finite sum of
these squared updates along any orbit. The angular order is bounded,
so each updated field lies in a fixed bounded interval.

This is a discrete self-consistency iteration in the signed uniaxial
model. It does not select a particular limiting minimizer or supply a
microscopic orientational dynamics.
Catalogue id: PS-14. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Coelestis.SoftMatter

/-- One Gibbs self-consistency update of the scalar molecular field. -/
noncomputable def maierSaupeFieldUpdate (b x : ℝ) : ℝ :=
  maierSaupeDensityMoment (maierSaupeGibbsDensity x) / (2 * b)

private theorem polar_order_abs_le_one {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    |maierSaupePolarOrder u| ≤ 1 := by
  have huSq : u ^ 2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ u + 1 by linarith [hu.1])]
  unfold maierSaupePolarOrder
  exact abs_le.mpr ⟨by nlinarith only [sq_nonneg u], by linarith only [huSq]⟩

/-- The bounded angular quadrupole confines the updated field. -/
theorem maierSaupe_field_update_bound (b x : ℝ) (hb : 0 < b) :
    |maierSaupeFieldUpdate b x| ≤ 1 / (2 * b) := by
  let q := maierSaupeGibbsDensity x
  let μ := maierSaupeAngularMeasure
  obtain ⟨hNonneg, hq, hMass, hqP, _⟩ := maierSaupe_signed_gibbs_admissible x
  have hSupport : ∀ᵐ u ∂μ, u ∈ Ioc (-1 : ℝ) 1 := by
    unfold μ maierSaupeAngularMeasure
    exact Measure.ae_smul_measure (ae_restrict_mem (μ := volume) measurableSet_Ioc) _
  have hUpper : maierSaupeDensityMoment q ≤ 1 := by
    rw [← hMass]
    apply integral_mono_ae hqP hq
    filter_upwards [hSupport] with u hu
    have hP := abs_le.mp (polar_order_abs_le_one ⟨hu.1.le, hu.2⟩)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hP.2 (hNonneg u)
  have hLower : -1 ≤ maierSaupeDensityMoment q := by
    rw [← hMass, ← integral_neg]
    apply integral_mono_ae hq.neg hqP
    filter_upwards [hSupport] with u hu
    have hP := abs_le.mp (polar_order_abs_le_one ⟨hu.1.le, hu.2⟩)
    change -(q u) ≤ q u * maierSaupePolarOrder u
    simpa only [mul_neg, mul_one] using mul_le_mul_of_nonneg_left hP.1 (hNonneg u)
  change |maierSaupeDensityMoment q / (2 * b)| ≤ _
  have hbPos : 0 < 2 * b := mul_pos (by norm_num) hb
  rw [abs_div, abs_of_pos hbPos]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨hLower, hUpper⟩) hbPos.le

/-- The signed scalar free energy decreases by at least the squared step
times the inverse coupling. -/
theorem maierSaupe_field_update_descent (b x : ℝ) (hb : 0 < b) :
    maierSaupeIsotropicEnergy b (maierSaupeFieldUpdate b x) ≤
      maierSaupeIsotropicEnergy b x - b * (maierSaupeFieldUpdate b x - x) ^ 2 := by
  let q := maierSaupeGibbsDensity x
  let m := maierSaupeDensityMoment q
  let y := maierSaupeFieldUpdate b x
  have hLower := maierSaupe_signed_density_energy_lower b hb q (maierSaupe_signed_gibbs_admissible x)
  have hGibbs := maierSaupe_signed_gibbs_energy b hb x
  have hSquare : (m - 2 * b * x) ^ 2 / (4 * b) = b * (y - x) ^ 2 := by
    change (m - 2 * b * x) ^ 2 / (4 * b) = b * (m / (2 * b) - x) ^ 2
    field_simp [hb.ne'] <;> ring
  change maierSaupeIsotropicEnergy b y ≤ maierSaupeDensityEnergy b q at hLower
  change maierSaupeDensityEnergy b q = maierSaupeIsotropicEnergy b x -
    (m - 2 * b * x) ^ 2 / (4 * b) at hGibbs
  rw [hGibbs, hSquare] at hLower
  exact hLower

private theorem maier_saupe_energy_lower_bound (b x : ℝ) (hb : 0 < b) :
    -(1 / (4 * b)) ≤ maierSaupeIsotropicEnergy b x := by
  have hZ : maierSaupeAngularZ x ≤ Real.exp |x| := by
    let f (u : ℝ) := Real.exp (x * maierSaupePolarOrder u) / 2
    have hf : Continuous f := by dsimp only [f, maierSaupePolarOrder]; fun_prop
    have hIntegral : (∫ u in (-1 : ℝ)..1, f u) ≤ ∫ _u in (-1 : ℝ)..1, Real.exp |x| / 2 := by
      apply intervalIntegral.integral_mono_on (by norm_num) (hf.intervalIntegrable _ _)
        intervalIntegrable_const
      intro u hu
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply Real.exp_le_exp.mpr
      calc
        x * maierSaupePolarOrder u ≤ |x * maierSaupePolarOrder u| := le_abs_self _
        _ ≤ |x| := by
          rw [abs_mul]
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left (polar_order_abs_le_one hu) (abs_nonneg x)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hIntegral
    change maierSaupeAngularZ x ≤ (1 - (-1 : ℝ)) * (Real.exp |x| / 2) at hIntegral
    linarith only [hIntegral]
  have hLog := (Real.log_le_iff_le_exp (maierSaupeAngularZ_pos x)).2 hZ
  have hSquare : b * (|x| - 1 / (2 * b)) ^ 2 = b * x ^ 2 - |x| + 1 / (4 * b) := by
    rw [← sq_abs x]
    field_simp [hb.ne'] <;> ring
  have hPos := mul_nonneg hb.le (sq_nonneg (|x| - 1 / (2 * b)))
  change -(1 / (4 * b)) ≤ b * x ^ 2 - Real.log (maierSaupeAngularZ x)
  linarith only [hLog, hSquare, hPos]

/-- The energy above the global lower bound pays for every squared
update in the discrete iteration. -/
theorem maierSaupe_field_iteration_residual_budget (b x : ℝ) (hb : 0 < b) :
    let orbit (n : ℕ) := (maierSaupeFieldUpdate b)^[n] x
    let cost (n : ℕ) := b * (orbit (n + 1) - orbit n) ^ 2
    Summable cost ∧ (∑' n, cost n) ≤ maierSaupeIsotropicEnergy b x + 1 / (4 * b) := by
  let orbit (n : ℕ) := (maierSaupeFieldUpdate b)^[n] x
  let cost (n : ℕ) := b * (orbit (n + 1) - orbit n) ^ 2
  have hNonneg (n : ℕ) : 0 ≤ cost n := mul_nonneg hb.le (sq_nonneg _)
  have hStep (n : ℕ) : orbit (n + 1) = maierSaupeFieldUpdate b (orbit n) :=
    Function.iterate_succ_apply' _ _ _
  have hSum (n : ℕ) : (∑ i ∈ Finset.range n, cost i) ≤
      maierSaupeIsotropicEnergy b x - maierSaupeIsotropicEnergy b (orbit n) := by
    induction n with
    | zero => simp [orbit]
    | succ n ih =>
      have hDecrease := maierSaupe_field_update_descent b (orbit n) hb
      rw [← hStep n] at hDecrease
      have hCost : maierSaupeIsotropicEnergy b (orbit (n + 1)) ≤
          maierSaupeIsotropicEnergy b (orbit n) - cost n := hDecrease
      rw [Finset.sum_range_succ]
      linarith only [ih, hCost]
  have hBudget (n : ℕ) : (∑ i ∈ Finset.range n, cost i) ≤
      maierSaupeIsotropicEnergy b x + 1 / (4 * b) := by
    have hLower := maier_saupe_energy_lower_bound b (orbit n) hb
    linarith only [hSum n, hLower]
  exact ⟨summable_of_sum_range_le hNonneg hBudget, Real.tsum_le_of_sum_range_le hNonneg hBudget⟩

end Coelestis.SoftMatter
