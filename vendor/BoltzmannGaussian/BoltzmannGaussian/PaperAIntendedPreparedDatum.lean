import BoltzmannGaussian.PaperAPreparationModel
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Manuscript-intended prepared non-equilibrium datum for Paper A
-/

open MeasureTheory
noncomputable section
namespace BoltzmannGaussian

/-- The finite positive-order Hilbert correction appearing in the manuscript
prepared datum. -/
def paperAFiniteHilbertCorrection
    {α : Type*} {J : ℕ} (δ : ℝ) (F : Fin J → α → ℝ) (z : α) : ℝ :=
  ∑ j, δ ^ (j.1 + 1) * F j z

/-- Exact manuscript datum `M + Σ δ^(j+1) F_j + δ³ c(G-A_G Φ)`. -/
def paperAIntendedPreparedDatum
    {α : Type*} {J : ℕ}
    (δ c AG : ℝ) (M G Φ : α → ℝ) (F : Fin J → α → ℝ) (z : α) : ℝ :=
  M z + paperAFiniteHilbertCorrection δ F z +
    δ ^ 3 * massCorrectedRemainder c AG G Φ z

/-- A finite coefficient family with manuscript Maxwellian-power decay. -/
structure PaperAFiniteCoefficientDecayData
    (α : Type*) (J : ℕ) where
  coefficient : Fin J → α → ℝ
  profile : α → ℝ
  constant : Fin J → ℝ
  profile_nonneg : ∀ z, 0 ≤ profile z
  constant_nonneg : ∀ j, 0 ≤ constant j
  coefficient_le : ∀ j z, |coefficient j z| ≤ constant j * profile z

/-- The full finite Hilbert correction is bounded by one power of `δ` times
the sum of coefficient constants when `0 ≤ δ ≤ 1`. -/
theorem abs_paperAFiniteHilbertCorrection_le
    {α : Type*} {J : ℕ}
    (H : PaperAFiniteCoefficientDecayData α J)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (z : α) :
    |paperAFiniteHilbertCorrection δ H.coefficient z| ≤
      δ * (∑ j, H.constant j) * H.profile z := by
  unfold paperAFiniteHilbertCorrection
  calc
    |∑ j, δ ^ (j.1 + 1) * H.coefficient j z| ≤
        ∑ j, |δ ^ (j.1 + 1) * H.coefficient j z| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, δ * H.constant j * H.profile z := by
      apply Finset.sum_le_sum
      intro j _hj
      rw [abs_mul, abs_pow, abs_of_nonneg hδ0]
      have hpow : δ ^ (j.1 + 1) ≤ δ := by
        rw [pow_succ]
        exact mul_le_of_le_one_left hδ0
          (pow_le_one₀ hδ0 hδ1)
      calc
        δ ^ (j.1 + 1) * |H.coefficient j z| ≤
            δ * |H.coefficient j z| :=
          mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
        _ ≤ δ * (H.constant j * H.profile z) :=
          mul_le_mul_of_nonneg_left (H.coefficient_le j z) hδ0
        _ = δ * H.constant j * H.profile z := by ring
    _ = δ * (∑ j, H.constant j) * H.profile z := by
      rw [Finset.mul_sum, Finset.sum_mul]

/-- Exact total-mass preservation of the intended prepared datum. -/
theorem integral_paperAIntendedPreparedDatum_eq_one
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {J : ℕ}
    {δ c AG : ℝ} {M G Φ : α → ℝ} {F : Fin J → α → ℝ}
    (hM : Integrable M μ) (hMmass : ∫ z, M z ∂μ = 1)
    (hF : ∀ j, Integrable (F j) μ)
    (hFmass : ∀ j, ∫ z, F j z ∂μ = 0)
    (hG : Integrable G μ) (hPhi : Integrable Φ μ)
    (hAG : ∫ z, G z ∂μ = AG) (hPhiMass : ∫ z, Φ z ∂μ = 1) :
    ∫ z, paperAIntendedPreparedDatum δ c AG M G Φ F z ∂μ = 1 := by
  have hfinite : Integrable (paperAFiniteHilbertCorrection δ F) μ := by
    unfold paperAFiniteHilbertCorrection
    exact integrable_finsetSum _ fun j _ => (hF j).const_mul _
  have hrem : Integrable (massCorrectedRemainder c AG G Φ) μ := by
    unfold massCorrectedRemainder
    exact (hG.sub (hPhi.const_mul AG)).const_mul c
  have hfun : (fun z => paperAIntendedPreparedDatum δ c AG M G Φ F z) =
      (M + paperAFiniteHilbertCorrection δ F) +
        fun z => δ ^ 3 * massCorrectedRemainder c AG G Φ z := by
    funext z
    simp [paperAIntendedPreparedDatum]
  rw [hfun]
  change (∫ z, (M z + paperAFiniteHilbertCorrection δ F z) +
    δ ^ 3 * massCorrectedRemainder c AG G Φ z ∂μ) = 1
  have houter :
      (∫ z, (M z + paperAFiniteHilbertCorrection δ F z) +
        δ ^ 3 * massCorrectedRemainder c AG G Φ z ∂μ) =
      (∫ z, M z + paperAFiniteHilbertCorrection δ F z ∂μ) +
        ∫ z, δ ^ 3 * massCorrectedRemainder c AG G Φ z ∂μ := by
    exact integral_add (hM.add hfinite) (hrem.const_mul (δ ^ 3))
  have hinner :
      (∫ z, M z + paperAFiniteHilbertCorrection δ F z ∂μ) =
        (∫ z, M z ∂μ) + ∫ z, paperAFiniteHilbertCorrection δ F z ∂μ := by
    exact integral_add hM hfinite
  have hscale :
      (∫ z, δ ^ 3 * massCorrectedRemainder c AG G Φ z ∂μ) =
        δ ^ 3 * ∫ z, massCorrectedRemainder c AG G Φ z ∂μ := by
    exact integral_const_mul (δ ^ 3) (massCorrectedRemainder c AG G Φ)
  rw [houter, hinner, hscale, hMmass]
  have hfiniteZero : ∫ z, paperAFiniteHilbertCorrection δ F z ∂μ = 0 := by
    unfold paperAFiniteHilbertCorrection
    rw [integral_finsetSum _ fun j _ => (hF j).const_mul _]
    simp_rw [integral_const_mul, hFmass, mul_zero, Finset.sum_const_zero]
  rw [hfiniteZero, preparedRemainderData_zeroMass
    { G := G, Φ := Φ, c := c, AG := AG,
      integrable_G := hG, integrable_Φ := hPhi,
      integral_G := hAG, integral_Φ := hPhiMass }]
  ring

/-- Outside the compact correction region, the exact manuscript datum is
nonnegative under the two Gaussian-tail alternatives used in the proof. -/
theorem paperAIntendedPreparedDatum_nonnegative_outside
    {α : Type*} {J : ℕ}
    (H : PaperAFiniteCoefficientDecayData α J)
    {δ c AG : ℝ} {M G Φ : α → ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hc : 0 ≤ c)
    (hM : ∀ z, 0 ≤ M z) (hG : ∀ z, 0 ≤ G z)
    (S : Set α) (hPhiOutside : ∀ z ∉ S, Φ z = 0)
    (hregion : ∀ z ∉ S,
      δ * (∑ j, H.constant j) * H.profile z ≤ M z ∨
      δ * (∑ j, H.constant j) * H.profile z ≤ δ ^ 3 * c * G z) :
    ∀ z ∉ S,
      0 ≤ paperAIntendedPreparedDatum δ c AG M G Φ H.coefficient z := by
  intro z hz
  have hcoeff := abs_paperAFiniteHilbertCorrection_le H hδ0 hδ1 z
  have hcorr :
      -(δ * (∑ j, H.constant j) * H.profile z) ≤
        paperAFiniteHilbertCorrection δ H.coefficient z := by
    exact (neg_le_of_abs_le hcoeff)
  have htail : 0 ≤ δ ^ 3 * c * G z :=
    mul_nonneg (mul_nonneg (pow_nonneg hδ0 3) hc) (hG z)
  rcases hregion z hz with hbase | htaildom
  · unfold paperAIntendedPreparedDatum massCorrectedRemainder
    rw [hPhiOutside z hz]
    simp only [mul_zero, sub_zero]
    nlinarith [hM z]
  · have heq : δ ^ 3 * c * G z = δ ^ 3 * (c * G z) := by ring
    rw [heq] at htaildom htail
    unfold paperAIntendedPreparedDatum massCorrectedRemainder
    rw [hPhiOutside z hz]
    simp only [mul_zero, sub_zero]
    nlinarith [hM z]

/-- Positivity on the compact correction region follows from the exact
half-base perturbation estimate. -/
theorem paperAIntendedPreparedDatum_positive_on_compact
    {α : Type*} {J : ℕ} {δ c AG : ℝ}
    {M G Φ : α → ℝ} {F : Fin J → α → ℝ} (S : Set α)
    {lower : α → ℝ}
    (hlower : ∀ z ∈ S, 0 < lower z)
    (hM : ∀ z ∈ S, lower z ≤ M z)
    (hpert : ∀ z ∈ S,
      |paperAFiniteHilbertCorrection δ F z +
        δ ^ 3 * massCorrectedRemainder c AG G Φ z| ≤ lower z / 2) :
    ∀ z ∈ S, 0 < paperAIntendedPreparedDatum δ c AG M G Φ F z := by
  intro z hz
  unfold paperAIntendedPreparedDatum
  have habs := hpert z hz
  have hl := neg_le_of_abs_le habs
  nlinarith [hlower z hz, hM z hz]

/-- The intended preparation is genuinely non-equilibrium whenever its finite
plus remainder correction is nonzero at one phase point. -/
theorem paperAIntendedPreparedDatum_ne_base
    {α : Type*} {J : ℕ} {δ c AG : ℝ}
    {M G Φ : α → ℝ} {F : Fin J → α → ℝ} {z : α}
    (hne : paperAFiniteHilbertCorrection δ F z +
      δ ^ 3 * massCorrectedRemainder c AG G Φ z ≠ 0) :
    paperAIntendedPreparedDatum δ c AG M G Φ F ≠ M := by
  intro heq
  have hz := congrFun heq z
  unfold paperAIntendedPreparedDatum at hz
  apply hne
  linarith

end BoltzmannGaussian
