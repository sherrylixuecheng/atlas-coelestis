import BoltzmannGaussian.PaperARealModel
import BoltzmannGaussian.HilbertPreparation

/-!
# Paper A concrete prepared remainder

This module formalizes the mass correction and pointwise positivity mechanism in
Paper A's fixed remainder `c (G - A_G Φ)`.
-/

open MeasureTheory

namespace BoltzmannGaussian

/-- The manuscript's fixed mass-corrected remainder. -/
def massCorrectedRemainder
    {α : Type*} (c AG : ℝ) (G Φ : α → ℝ) (z : α) : ℝ :=
  c * (G z - AG * Φ z)

/-- If `A_G = ∫G` and `∫Φ = 1`, the fixed remainder has exactly zero mass. -/
theorem massCorrectedRemainder_integral_zero
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {c AG : ℝ} {G Φ : α → ℝ}
    (hG : Integrable G μ) (hΦ : Integrable Φ μ)
    (hAG : ∫ z, G z ∂μ = AG) (hΦmass : ∫ z, Φ z ∂μ = 1) :
    ∫ z, massCorrectedRemainder c AG G Φ z ∂μ = 0 := by
  simp only [massCorrectedRemainder]
  rw [integral_const_mul, integral_sub hG (hΦ.const_mul AG), integral_const_mul,
    hAG, hΦmass]
  ring

/-- Outside the compact correction, the prepared datum is nonnegative whenever
either the Maxwellian base or the added tail absorbs the coefficient error. -/
theorem preparedDatum_nonnegative_twoRegion
    {α : Type*} {base correction tail error : α → ℝ}
    (hbase : ∀ z, 0 ≤ base z)
    (htail : ∀ z, 0 ≤ tail z)
    (hcorrection : ∀ z, -error z ≤ correction z)
    (hregion : ∀ z, error z ≤ base z ∨ error z ≤ tail z) :
    ∀ z, 0 ≤ base z + correction z + tail z := by
  intro z
  exact twoRegionPreparedPositivity (hbase z) (htail z)
    (hcorrection z) (hregion z)

/-- On the fixed compact correction region, a perturbation bounded by half a
positive base preserves strict positivity. -/
theorem preparedDatum_positive_compact
    {α : Type*} {base correction lower : α → ℝ}
    (hlower : ∀ z, 0 < lower z)
    (hbase : ∀ z, lower z ≤ base z)
    (hcorrection : ∀ z, |correction z| ≤ lower z / 2) :
    ∀ z, 0 < base z + correction z := by
  intro z
  exact compactPreparedPositivity (hlower z) (hbase z) (hcorrection z)

/-- Combined concrete preparation record used by the final Paper A application. -/
structure PreparedRemainderData (α : Type*) [MeasurableSpace α] (μ : Measure α) where
  G : α → ℝ
  Φ : α → ℝ
  c : ℝ
  AG : ℝ
  integrable_G : Integrable G μ
  integrable_Φ : Integrable Φ μ
  integral_G : ∫ z, G z ∂μ = AG
  integral_Φ : ∫ z, Φ z ∂μ = 1

/-- Every concrete preparation record produces a fixed zero-mass remainder. -/
theorem preparedRemainderData_zeroMass
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (R : PreparedRemainderData α μ) :
    ∫ z, massCorrectedRemainder R.c R.AG R.G R.Φ z ∂μ = 0 :=
  massCorrectedRemainder_integral_zero R.integrable_G R.integrable_Φ
    R.integral_G R.integral_Φ

end BoltzmannGaussian
