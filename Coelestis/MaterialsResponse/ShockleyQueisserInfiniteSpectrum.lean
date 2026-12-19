import Coelestis.MaterialsResponse.ShockleyQueisserSpectralWindow
import Mathlib

/-!
# MR-15 · Infinite upper spectral cutoff at positive band gap

For positive temperature and band gap, the denominator of the Planck
photon-number spectrum can be factored to bound the integrand by a
constant times energy squared times a decaying exponential. The
infinite-range generation and dark-current integrals are therefore
finite, and the radiative diode efficiency at a fixed band gap and
voltage converges as the upper cutoff tends to infinity.
Optimization on unbounded parameter ranges and numerical maximizers
are outside this result.
-/

set_option autoImplicit false
namespace Coelestis.MaterialsResponse

open Filter MeasureTheory Set
open scoped Topology

/-- Above any positive band gap the Planck photon-number spectrum is integrable. -/
theorem planck_photonSpectrum_integrableOn (T g : ℝ) (hT : 0 < T) (hg : 0 < g) :
    IntegrableOn (planckPhotonSpectrum T) (Ioi g) := by
  let D := 1 - Real.exp (-(g / T))
  have hD : 0 < D := by
    dsimp [D]
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos hg hT)))
  have hExp : IntegrableOn (fun e : ℝ => e ^ 2 * Real.exp (-(e / T))) (Ioi 0) := by
    simpa only [Real.rpow_one, Real.rpow_two, div_eq_mul_inv, neg_mul, mul_comm T⁻¹] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 2) (b := T⁻¹)
        (by norm_num) (by norm_num) (inv_pos.mpr hT))
  have hBoundInt : IntegrableOn (fun e : ℝ => e ^ 2 * Real.exp (-(e / T)) / D) (Ioi g) :=
    (hExp.mono_set (Ioi_subset_Ioi hg.le)).div_const D
  have hm : Measurable (planckPhotonSpectrum T) := by
    unfold planckPhotonSpectrum
    fun_prop
  refine Integrable.mono' hBoundInt hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with e he
  have he0 : 0 < e := hg.trans he
  have hE : 1 < Real.exp (e / T) := Real.one_lt_exp_iff.mpr (div_pos he0 hT)
  have hDle : D ≤ 1 - Real.exp (-(e / T)) := by
    apply sub_le_sub_left
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (div_le_div_of_nonneg_right he.le hT.le)
  have hEq : planckPhotonSpectrum T e = e ^ 2 * Real.exp (-(e / T)) /
      (1 - Real.exp (-(e / T))) := by
    rw [planckPhotonSpectrum, Real.exp_neg]
    have hn := (Real.exp_pos (e / T)).ne'
    have h' : 1 - (Real.exp (e / T))⁻¹ ≠ 0 := by simpa only [Real.exp_neg] using (hD.trans_le hDle).ne'
    field_simp [hn, hE.ne', h'] <;> ring
  have hNonneg : 0 ≤ planckPhotonSpectrum T e :=
    div_nonneg (sq_nonneg e) (sub_nonneg.mpr hE.le)
  rw [Real.norm_of_nonneg hNonneg, hEq]
  exact div_le_div_of_nonneg_left (by positivity) hD hDle

/-- Removing the upper cutoff gives the half-line spectral integral. -/
theorem planck_photonSpectrum_window_tendsto (T g : ℝ) (hT : 0 < T) (hg : 0 < g) :
    Tendsto (fun c => ∫ e in g..c, planckPhotonSpectrum T e) atTop
      (𝓝 (∫ e in Ioi g, planckPhotonSpectrum T e)) :=
  intervalIntegral_tendsto_integral_Ioi g (planck_photonSpectrum_integrableOn T g hT hg) tendsto_id

/-- Pointwise convergence of the radiative diode efficiency with its full photon spectra. -/
theorem spectralWindowEfficiency_tendsto (source cell gain emission incident g v : ℝ)
    (hSource : 0 < source) (hCell : 0 < cell) (hg : 0 < g) :
    Tendsto (fun c => spectralWindowEfficiency source cell c gain emission incident (g, v)) atTop
      (𝓝 (v * (gain * (∫ e in Ioi g, planckPhotonSpectrum source e) -
        emission * (∫ e in Ioi g, planckPhotonSpectrum cell e) * (Real.exp v - 1)) / incident)) := by
  have hG := (planck_photonSpectrum_window_tendsto source g hSource hg).const_mul gain
  have hD := (planck_photonSpectrum_window_tendsto cell g hCell hg).const_mul emission
  simpa only [spectralWindowEfficiency] using
    ((hG.sub (hD.mul_const (Real.exp v - 1))).const_mul v).div_const incident

end Coelestis.MaterialsResponse
