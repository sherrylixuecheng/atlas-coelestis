import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# One-particle pole from an isolated mass atom (QF-07 supplement)

Given a finite spectral measure split into a one-particle atom and a
remainder separated by a positive mass-square gap, its scalar resolvent
has a simple external pole. The punctured complex ball of half the gap has
a uniformly bounded remainder. Multiplying by the shell offset cancels the
atom denominator and gives a quantitative residue estimate. Deriving the
spectral representation for a general correlator and the in/out reduction
remain open.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Coelestis.QuantumFieldTheory

set_option autoImplicit false


/-- A supplied mass-square spectral resolvent. -/
noncomputable def scalarSpectralResolvent (μ : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ s, (z - (s : ℂ))⁻¹ ∂μ

/-- In the presence of a spectral gap, the normalized residue has a linear
error bound in the shell offset, even for a continuous remainder measure. -/
theorem scalarSpectralResolvent_isolated_pole (μ : Measure ℝ) [IsFiniteMeasure μ]
    (m δ : ℝ) (weight : ℝ≥0∞) (hWeight : weight ≠ ⊤)
    (hGap : 0 < δ) (hSupport : ∀ᵐ s ∂μ, δ ≤ |s - m|)
    (z : ℂ) (hOff : z ≠ (m : ℂ)) (hNear : ‖z - (m : ℂ)‖ ≤ δ / 2) :
    ‖(z - (m : ℂ)) * scalarSpectralResolvent (weight • Measure.dirac m + μ) z -
      (weight.toReal : ℂ)‖ ≤ ‖z - (m : ℂ)‖ * (2 / δ * μ.real univ) := by
  let K := fun s : ℝ => (z - (s : ℂ))⁻¹
  have hBound : ∀ᵐ s ∂μ, ‖K s‖ ≤ 2 / δ := by
    filter_upwards [hSupport] with s hs
    have h := norm_add_le ((s : ℂ) - z) (z - (m : ℂ))
    rw [show (s : ℂ) - z + (z - (m : ℂ)) = ((s - m : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs] at h
    have hFar : δ / 2 ≤ ‖z - (s : ℂ)‖ := by
      rw [norm_sub_rev (s : ℂ) z] at h
      linarith
    change ‖(z - (s : ℂ))⁻¹‖ ≤ _
    rw [norm_inv, ← one_div]
    have hHalf : 0 < δ / 2 := by positivity
    have hInv := div_le_div_of_nonneg_left (zero_le_one : (0 : ℝ) ≤ 1) hHalf hFar
    simpa only [one_div_div] using hInv
  have hMeas : AEStronglyMeasurable K μ :=
    (by fun_prop : Measurable K).aestronglyMeasurable
  have hTail : Integrable K μ := (integrable_const (2 / δ)).mono' hMeas hBound
  have hAtom : Integrable K (weight • Measure.dirac m) :=
    (integrable_dirac (by simp)).smul_measure hWeight
  have hTailBound := norm_integral_le_of_norm_le_const hBound
  have hCancel : (z - (m : ℂ)) * ((weight.toReal : ℂ) * (z - (m : ℂ))⁻¹) =
      (weight.toReal : ℂ) := by
    rw [mul_left_comm, mul_inv_cancel₀ (sub_ne_zero.mpr hOff), mul_one]
  change ‖(z - (m : ℂ)) * (∫ s, K s ∂(weight • Measure.dirac m + μ)) - _‖ ≤ _
  rw [integral_add_measure hAtom hTail, integral_smul_measure, integral_dirac,
    Complex.real_smul, mul_add]
  change ‖(z - (m : ℂ)) * ((weight.toReal : ℂ) * (z - (m : ℂ))⁻¹) +
    (z - (m : ℂ)) * (∫ s, K s ∂μ) - (weight.toReal : ℂ)‖ ≤ _
  rw [hCancel, add_sub_cancel_left, norm_mul]
  exact mul_le_mul_of_nonneg_left hTailBound (norm_nonneg _)
end Coelestis.QuantumFieldTheory
