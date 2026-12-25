import Coelestis.MaterialsResponse.ShockleyQueisserOpenCircuitTail

/-! Tests for the affine open-circuit bound on the unbounded Planck spectrum (MR-15). -/

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace Coelestis.MaterialsResponse.ShockleyQueisserOpenCircuitTailTest

open Coelestis.MaterialsResponse

/-- Known answer: at photon energy `T log 2` the Bose factor is `1/(2-1) = 1`,
so the spectrum at `T = 1` equals `(log 2)²`. -/
example : planckPhotonSpectrum 1 (Real.log 2) = Real.log 2 ^ 2 := by
  simp [planckPhotonSpectrum, Real.exp_log]
  norm_num

/-- The spectrum is nonnegative above energy one. -/
lemma spectrum_nonneg {T e : ℝ} (hT : 0 < T) (he : 0 < e) : 0 ≤ planckPhotonSpectrum T e := by
  unfold planckPhotonSpectrum
  have hExp : 1 < Real.exp (e / T) := Real.one_lt_exp_iff.mpr (div_pos he hT)
  exact div_nonneg (sq_nonneg e) (by linarith)

lemma tail_nonneg {T g : ℝ} (hT : 0 < T) (hg : 1 ≤ g) :
    0 ≤ ∫ e in Ioi g, planckPhotonSpectrum T e :=
  setIntegral_nonneg measurableSet_Ioi fun e he =>
    spectrum_nonneg hT (by linarith [mem_Ioi.mp he])

/-- Witness of the tail lower bound at cell temperature `T = 2` and gap `g = 3`. -/
example : Real.exp (-(3 + 1) / 2) ≤ ∫ e in Ioi (3 : ℝ), planckPhotonSpectrum 2 e :=
  planck_photon_spectrum_tail_lower (by norm_num) (by norm_num)

/-- Witness of the affine open-circuit bound: source temperature `2`, cell
temperature `1`, unit gain and emission, gap `g = 3`. -/
example :
    0 < 1 * (∫ e in Ioi (3 : ℝ), planckPhotonSpectrum 1 e) ∧
      Real.log (1 + 1 * (∫ e in Ioi (3 : ℝ), planckPhotonSpectrum 2 e) /
        (1 * (∫ e in Ioi (3 : ℝ), planckPhotonSpectrum 1 e))) ≤
      Real.log (1 + 1 * (∫ e in Ioi (1 : ℝ), planckPhotonSpectrum 2 e) / 1) + (3 + 1) / 1 :=
  shockley_queisser_open_circuit_affine 2 1 1 1 3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Dark current above any gap `g ≥ 1` at cell temperature one is positive. -/
lemma dark_pos {g : ℝ} (hg : 1 ≤ g) : 0 < ∫ e in Ioi g, planckPhotonSpectrum 1 e := by
  have h := (shockley_queisser_open_circuit_affine 2 1 1 1 g (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hg).1
  simpa using h

/-- A strictly positive operating voltage below open circuit:
`v = log (1 + G / (2 D))`, so that `D (e^v - 1) = G / 2`. -/
noncomputable def halfVoltage (g : ℝ) : ℝ :=
  Real.log (1 + (∫ e in Ioi g, planckPhotonSpectrum 2 e) /
    (2 * ∫ e in Ioi g, planckPhotonSpectrum 1 e))

lemma quotient_nonneg {g : ℝ} (hg : 1 ≤ g) :
    0 ≤ (∫ e in Ioi g, planckPhotonSpectrum 2 e) / (2 * ∫ e in Ioi g, planckPhotonSpectrum 1 e) :=
  div_nonneg (tail_nonneg (by norm_num) hg) (by linarith [dark_pos hg])

/-- Witness of the large-gap power limit with the nonzero voltage selection
`halfVoltage`, whose output power is `v · G / 2 ≥ 0`. -/
example : Tendsto (fun g => halfVoltage g * (1 * (∫ e in Ioi g, planckPhotonSpectrum 2 e) -
      1 * (∫ e in Ioi g, planckPhotonSpectrum 1 e) * (Real.exp (halfVoltage g) - 1)))
      atTop (𝓝 0) := by
  refine shockley_queisser_planck_power_tendsto_zero 2 1 1 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) halfVoltage ?_ ?_
  · intro g hg
    have hQ := quotient_nonneg hg
    exact Real.log_nonneg (by linarith)
  · intro g hg
    have hQ := quotient_nonneg hg
    have hD := dark_pos hg
    have hG := tail_nonneg (T := 2) (by norm_num) hg
    have hArg : 0 < 1 + (∫ e in Ioi g, planckPhotonSpectrum 2 e) /
        (2 * ∫ e in Ioi g, planckPhotonSpectrum 1 e) := by linarith
    have hv : 0 ≤ halfVoltage g := Real.log_nonneg (by linarith)
    have hPower : 1 * (∫ e in Ioi g, planckPhotonSpectrum 2 e) -
        1 * (∫ e in Ioi g, planckPhotonSpectrum 1 e) * (Real.exp (halfVoltage g) - 1) =
        (∫ e in Ioi g, planckPhotonSpectrum 2 e) / 2 := by
      rw [halfVoltage, Real.exp_log hArg]
      field_simp
      ring
    rw [hPower]
    exact mul_nonneg hv (by linarith)

end Coelestis.MaterialsResponse.ShockleyQueisserOpenCircuitTailTest
