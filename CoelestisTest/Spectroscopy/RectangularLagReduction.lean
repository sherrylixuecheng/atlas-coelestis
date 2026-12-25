import Coelestis.Spectroscopy.RectangularLagReduction

/-!
# Tests for SP-13 · rectangular window and triangular lag weight

**Known answer.** Overlap length of `[0, 4]` with its shift by `u = −1` is `3`.

**Witness (`rectangular_lag_integral`).** Kernel `g ≡ 1`, window `T = 2`. The joint indicator is
integrable because the lag region lies in `[0, 2] × [−2, 2]`. The theorem turns the
double window integral `T² = 4` into the area of the triangular weight: `∫ max(2 − |u|, 0) du = 4`.

**Witness (`stationary_expected_periodogram_lag`).** The pure tone `D(t) = e^{it}` (the same on
every sample of the one-point probability space `δ₀`) has stationary covariance
`C(u) = e^{iu}`. Demodulated at its own frequency `ν = 1/(2π)` it becomes the constant `1`, so the
expected periodogram over `T = 2` is `4`, which the theorem equates to the triangular-lag
integral of `phase · C`.
-/

set_option autoImplicit false

namespace Coelestis.Spectroscopy.RectangularLagReductionTest

open MeasureTheory Set Filter
open scoped ComplexConjugate
open Coelestis.Spectroscopy

/-- **Known answer.** Overlap volume at `T = 4`, `u = −1`. -/
example : volume.real {s : ℝ | s ∈ Icc 0 4 ∧ (-1 : ℝ) + s ∈ Icc 0 4} = 3 := by
  rw [rectangular_lag_overlap_volume]
  norm_num

/-- The lag-overlap region `{(s, u) : s ∈ [0,2], u + s ∈ [0,2]}`. -/
private def lagRegion : Set (ℝ × ℝ) := {p | p.1 ∈ Icc 0 2 ∧ p.2 + p.1 ∈ Icc 0 2}

private lemma lagRegion_meas : MeasurableSet lagRegion :=
  (measurableSet_Icc.preimage measurable_fst).inter
    (measurableSet_Icc.preimage (measurable_snd.add measurable_fst))

private lemma lagRegion_sub : lagRegion ⊆ Icc 0 2 ×ˢ Icc (-2) 2 := by
  rintro ⟨s, u⟩ ⟨⟨hs0, hs2⟩, ⟨h0, h2⟩⟩
  simp only [mem_prod, mem_Icc]
  refine ⟨⟨hs0, hs2⟩, ?_, ?_⟩ <;> linarith

private lemma hJ : Integrable (fun p : ℝ × ℝ =>
      ({s : ℝ | s ∈ Icc 0 2 ∧ p.2 + s ∈ Icc 0 2}).indicator (fun _ => (fun _ => (1 : ℂ)) p.2) p.1)
      ((volume : Measure ℝ).prod volume) := by
  have hfun : (fun p : ℝ × ℝ =>
      ({s : ℝ | s ∈ Icc 0 2 ∧ p.2 + s ∈ Icc 0 2}).indicator (fun _ => (fun _ => (1 : ℂ)) p.2) p.1)
      = lagRegion.indicator (fun _ => (1 : ℂ)) := by
    funext p; simp [Set.indicator, lagRegion]
  rw [hfun, integrable_indicator_iff lagRegion_meas]
  refine integrableOn_const ?_
  refine ne_of_lt (lt_of_le_of_lt (measure_mono lagRegion_sub) ?_)
  rw [Measure.prod_prod]
  simp [Real.volume_Icc, ENNReal.mul_lt_top]

/-- **Witness and known answer.** `rectangular_lag_integral` for `g ≡ 1`, `T = 2`: the triangular
weight has area `T² = 4`. -/
example : ∫ u : ℝ, ((max (2 - |u|) 0 : ℝ) : ℂ) * (fun _ => (1 : ℂ)) u = 4 := by
  rw [← rectangular_lag_integral 2 (fun _ => 1) hJ]
  simp
  norm_num

/-- A pure tone `e^{it}`, the same on every sample. -/
private noncomputable def tone : ℝ → ℝ → ℂ := fun _ t => Complex.exp ((t : ℂ) * Complex.I)
private noncomputable def toneCov : ℝ → ℂ := fun u => Complex.exp ((u : ℂ) * Complex.I)
private noncomputable def ν0 : ℝ := 1 / (2 * Real.pi)

private lemma demod_one (ω t : ℝ) : demodulatedDipole tone ν0 ω t = 1 := by
  rw [demodulatedDipole, dipolePeriodogramPhase, tone, ← Complex.exp_add]
  have : (-2 * Real.pi * t * ν0 : ℝ) = -t := by
    rw [ν0]; field_simp [Real.pi_ne_zero]
  rw [this]; push_cast; ring_nf; simp

private lemma tone_stat : ∀ t s, (∫ ω, tone ω t * conj (tone ω s) ∂(Measure.dirac (0 : ℝ))) =
    toneCov (t - s) := by
  intro t s
  rw [integral_dirac]
  simp only [tone, toneCov, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [← Complex.exp_add]; push_cast; ring_nf

private lemma tone_joint : Integrable (fun p : ℝ × (ℝ × ℝ) =>
      demodulatedDipole tone ν0 p.1 p.2.1 * conj (demodulatedDipole tone ν0 p.1 p.2.2))
      ((Measure.dirac (0 : ℝ)).prod ((volume.restrict (Icc 0 2)).prod (volume.restrict (Icc 0 2)))) := by
  simp only [demod_one, map_one, mul_one]
  exact integrable_const _

/-- **Witness and known answer.** `stationary_expected_periodogram_lag` for the tone demodulated
at its own frequency: the expected periodogram is `T² = 4`. -/
example : ∫ u : ℝ, ((max (2 - |u|) 0 : ℝ) : ℂ) * (dipolePeriodogramPhase ν0 u * toneCov u) = 4 := by
  rw [← stationary_expected_periodogram_lag (Measure.dirac (0 : ℝ)) tone toneCov ν0 2
    tone_joint tone_stat, integral_dirac]
  simp only [demod_one]
  simp
  norm_num

end Coelestis.Spectroscopy.RectangularLagReductionTest
