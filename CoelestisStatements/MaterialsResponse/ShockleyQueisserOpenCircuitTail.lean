import CoelestisStatements.MaterialsResponse.ShockleyQueisserBandGapTail
import CoelestisStatements.MaterialsResponse.ShockleyQueisserDiode
import CoelestisStatements.MaterialsResponse.ShockleyQueisserInfiniteSpectrum

/-!
# MR-15 · Affine open-circuit bound for the unbounded Planck spectrum

For a gap g ≥ 1, a one-unit window above g gives a lower
bound on dark current proportional to exp(−(g+1)/Tcell).
The incident generation is bounded by the full source tail
above one. The reduced open-circuit voltage is consequently
bounded by a constant plus g/Tcell. This provides the
voltage control needed on the unbounded gap domain.
-/

set_option autoImplicit false
open MeasureTheory Set intervalIntegral Filter
open scoped Topology

namespace Coelestis.MaterialsResponse

private theorem planck_spectrum_nonneg {T e : ℝ} (hT : 0 < T) (he : 0 < e) :
    0 ≤ planckPhotonSpectrum T e := by
  unfold planckPhotonSpectrum
  exact div_nonneg (sq_nonneg _) (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (div_nonneg he.le hT.le)))

theorem planck_photon_spectrum_tail_lower {T g : ℝ} (hT : 0 < T) (hg : 1 ≤ g) :
    Real.exp (-(g + 1) / T) ≤ ∫ e in Ioi g, planckPhotonSpectrum T e := by
  have hg₀ : 0 < g := zero_lt_one.trans_le hg
  have hle : g ≤ g + 1 := by linarith
  have htail := planck_photonSpectrum_integrableOn T g hT hg₀
  have hwindow : IntervalIntegrable (planckPhotonSpectrum T) volume g (g + 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr
      (htail.mono_set fun _ hx => hx.1)
  let c := Real.exp (-(g + 1) / T)
  have hp (e : ℝ) (he : e ∈ Icc g (g + 1)) : c ≤ planckPhotonSpectrum T e := by
    have he₁ := hg.trans he.1
    have he₀ := hg₀.trans_le he.1
    have hsq : 1 ≤ e ^ 2 := by nlinarith
    have hd : 0 < Real.exp (e / T) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos he₀ hT))
    have hdle : Real.exp (e / T) - 1 ≤ Real.exp ((g + 1) / T) := by
      exact (sub_le_self _ zero_le_one).trans
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right he.2 hT.le))
    have hp : c * Real.exp ((g + 1) / T) = 1 := by
      dsimp only [c]
      rw [neg_div, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    unfold planckPhotonSpectrum
    exact (le_div_iff₀ hd).mpr
      ((mul_le_mul_of_nonneg_left hdle (Real.exp_pos _).le).trans (hp.le.trans hsq))
  calc
    _ = ∫ _ : ℝ in g..g + 1, c := by
      change c = _
      rw [intervalIntegral.integral_const]
      simp
    _ ≤ ∫ e in g..g + 1, planckPhotonSpectrum T e :=
      intervalIntegral.integral_mono_on hle (intervalIntegrable_const) hwindow hp
    _ ≤ _ := by
      rw [intervalIntegral.integral_of_le hle]
      refine setIntegral_mono_set htail ?_ (ae_of_all _ fun _ hx => hx.1)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with e he
      exact planck_spectrum_nonneg hT (hg₀.trans he)

theorem shockley_queisser_open_circuit_affine (source cell gain emission g : ℝ)
    (hSource : 0 < source) (hCell : 0 < cell) (hGain : 0 ≤ gain) (hEmission : 0 < emission)
    (hg : 1 ≤ g) :
    let G := gain * (∫ e in Ioi g, planckPhotonSpectrum source e)
    let D := emission * (∫ e in Ioi g, planckPhotonSpectrum cell e)
    let B := gain * (∫ e in Ioi (1 : ℝ), planckPhotonSpectrum source e)
    0 < D ∧ Real.log (1 + G / D) ≤ Real.log (1 + B / emission) + (g + 1) / cell := by
  intro G D B
  have hg₀ : 0 < g := zero_lt_one.trans_le hg
  have hG₀ : 0 ≤ G := by
    apply mul_nonneg hGain
    apply MeasureTheory.integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with e he
    exact planck_spectrum_nonneg hSource (hg₀.trans he)
  have hGB : G ≤ B := by
    apply mul_le_mul_of_nonneg_left _ hGain
    refine setIntegral_mono_set (planck_photonSpectrum_integrableOn source 1 hSource zero_lt_one)
      ?_ (ae_of_all _ fun _ he => lt_of_le_of_lt hg he)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with e he
    exact planck_spectrum_nonneg hSource (zero_lt_one.trans he)
  let q := (g + 1) / cell
  have hq : 0 ≤ q := div_nonneg (by linarith) hCell.le
  have hDlower : emission * Real.exp (-q) ≤ D := by
    have h := planck_photon_spectrum_tail_lower hCell hg
    rw [neg_div] at h
    exact mul_le_mul_of_nonneg_left h hEmission.le
  have hD : 0 < D := (mul_pos hEmission (Real.exp_pos _)).trans_le hDlower
  have hqr : G / D ≤ (B / emission) * Real.exp q := by
    calc
      _ ≤ B / D := div_le_div_of_nonneg_right hGB hD.le
      _ ≤ B / (emission * Real.exp (-q)) :=
        div_le_div_of_nonneg_left (hG₀.trans hGB) (mul_pos hEmission (Real.exp_pos _)) hDlower
      _ = _ := by rw [Real.exp_neg]; field_simp [hEmission.ne', Real.exp_ne_zero q]
  refine ⟨hD, ?_⟩
  have hB : 0 < 1 + B / emission := by
    have h := div_nonneg (hG₀.trans hGB) hEmission.le
    linarith
  calc
    Real.log (1 + G / D) ≤ Real.log ((1 + B / emission) * Real.exp q) := by
      apply Real.log_le_log (by positivity : 0 < 1 + G / D)
      linarith [Real.one_le_exp_iff.mpr hq]
    _ = _ := by rw [Real.log_mul hB.ne' (Real.exp_ne_zero q), Real.log_exp]

theorem planck_photon_energy_moment_integrable {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun e => e * planckPhotonSpectrum T e) (Ioi (1 : ℝ)) := by
  let D := 1 - Real.exp (-(1 / T))
  have hD : 0 < D := by
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos zero_lt_one hT)))
  have hExp : IntegrableOn (fun e : ℝ => e ^ 3 * Real.exp (-(e / T))) (Ioi 0) := by
    have cube (x : ℝ) : x ^ (3 : ℝ) = x ^ (3 : ℕ) := Real.rpow_natCast x 3
    simpa only [Real.rpow_one, cube, div_eq_mul_inv, neg_mul, mul_comm T⁻¹] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 3) (b := T⁻¹)
        (by norm_num) (by norm_num) (inv_pos.mpr hT))
  have hBound := (hExp.mono_set (Ioi_subset_Ioi zero_le_one)).div_const D
  have hm : Measurable (fun e => e * planckPhotonSpectrum T e) := by
    unfold planckPhotonSpectrum
    fun_prop
  refine Integrable.mono' hBound hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with e he
  have he₀ : 0 < e := zero_lt_one.trans (show 1 < e from he)
  have hnonneg := mul_nonneg he₀.le (planck_spectrum_nonneg hT he₀)
  have hDle : D ≤ 1 - Real.exp (-(e / T)) := by
    apply sub_le_sub_left
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (div_le_div_of_nonneg_right he.le hT.le)
  have hEq : e * planckPhotonSpectrum T e =
      e ^ 3 * Real.exp (-(e / T)) / (1 - Real.exp (-(e / T))) := by
    have heExp : 1 < Real.exp (e / T) := Real.one_lt_exp_iff.mpr (div_pos he₀ hT)
    have hne : 1 - (Real.exp (e / T))⁻¹ ≠ 0 := by
      simpa only [Real.exp_neg] using (hD.trans_le hDle).ne'
    rw [planckPhotonSpectrum, Real.exp_neg]
    field_simp [(Real.exp_pos (e / T)).ne', heExp.ne', hne] <;> ring
  rw [Real.norm_of_nonneg hnonneg, hEq]
  exact div_le_div_of_nonneg_left (by positivity) hD hDle

/-- Large-gap radiative power tends to zero along every nonnegative-voltage
selection that produces nonnegative power. -/
theorem shockley_queisser_planck_power_tendsto_zero (source cell gain emission : ℝ)
    (hSource : 0 < source) (hCell : 0 < cell) (hGain : 0 ≤ gain) (hEmission : 0 < emission)
    (v : ℝ → ℝ) (hv : ∀ g, 1 ≤ g → 0 ≤ v g)
    (hOut : ∀ g, 1 ≤ g →
      0 ≤ v g * (gain * (∫ e in Ioi g, planckPhotonSpectrum source e) -
        emission * (∫ e in Ioi g, planckPhotonSpectrum cell e) * (Real.exp (v g) - 1))) :
    Tendsto (fun g => v g * (gain * (∫ e in Ioi g, planckPhotonSpectrum source e) -
      emission * (∫ e in Ioi g, planckPhotonSpectrum cell e) * (Real.exp (v g) - 1)))
      atTop (𝓝 0) := by
  let B := gain * (∫ e in Ioi (1 : ℝ), planckPhotonSpectrum source e)
  let a := Real.log (1 + B / emission) + 1 / cell
  let b := cell⁻¹
  let s (e : ℝ) := gain * planckPhotonSpectrum source e
  let d (g : ℝ) := emission * (∫ e in Ioi g, planckPhotonSpectrum cell e)
  have hB : 0 ≤ B := by
    apply mul_nonneg hGain
    apply MeasureTheory.integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with e he
    exact planck_spectrum_nonneg hSource (zero_lt_one.trans he)
  have hRatio : 0 ≤ B / emission := div_nonneg hB hEmission.le
  have ha : 0 ≤ a :=
    add_nonneg (Real.log_nonneg (le_add_of_nonneg_right hRatio))
      (div_nonneg zero_le_one hCell.le)
  have hb : 0 ≤ b := inv_nonneg.mpr hCell.le
  have hInt := (planck_photonSpectrum_integrableOn source 1 hSource zero_lt_one).const_mul gain
  have hMom : IntegrableOn (fun e => (a + b * e) * s e) (Ioi (1 : ℝ)) := by
    have h1 := hInt.const_mul a
    have h2 := (planck_photon_energy_moment_integrable hSource).const_mul (b * gain)
    have heq : (fun e : ℝ => (a + b * e) * s e) =
        (fun e => a * (gain * planckPhotonSpectrum source e)) +
          (fun e => (b * gain) * (e * planckPhotonSpectrum source e)) := by
      funext e
      simp only [s, Pi.add_apply]
      ring
    rw [heq]
    exact h1.add h2
  have heq (g : ℝ) : (∫ e in Ioi g, s e) = gain * (∫ e in Ioi g, planckPhotonSpectrum source e) :=
    integral_const_mul _ _
  have hadm (g : ℝ) (hg : 1 ≤ g) : 0 < d g ∧ v g ≤ a + b * g := by
    have h := shockley_queisser_open_circuit_affine source cell gain emission g
      hSource hCell hGain hEmission hg
    have hD : 0 < d g := h.1
    refine ⟨hD, ?_⟩
    by_cases hz : v g = 0
    · rw [hz]
      exact add_nonneg ha (mul_nonneg hb (zero_le_one.trans hg))
    have hvp := lt_of_le_of_ne (hv g hg) (Ne.symm hz)
    have hout := hOut g hg
    have hout' := nonneg_of_mul_nonneg_right hout hvp
    have hexp : Real.exp (v g) ≤
        1 + gain * (∫ e in Ioi g, planckPhotonSpectrum source e) / d g := by
      have hprod : (Real.exp (v g) - 1) * d g ≤
          gain * (∫ e in Ioi g, planckPhotonSpectrum source e) := by
        rw [mul_comm]
        exact sub_nonneg.mp hout'
      have hm := (le_div_iff₀ hD).mpr hprod
      linarith
    have hpos : 0 < 1 + gain * (∫ e in Ioi g, planckPhotonSpectrum source e) / d g :=
      (Real.exp_pos _).trans_le hexp
    have hlog := Real.log_le_log (Real.exp_pos _) hexp
    rw [Real.log_exp] at hlog
    have hconv : Real.log (1 + B / emission) + (g + 1) / cell = a + b * g := by
      dsimp [a, b]
      rw [add_div, div_eq_mul_inv g]
      ring
    exact hlog.trans (h.2.trans_eq hconv)
  have h := radiative_band_gap_power_tail s a b 1 ha hb zero_le_one
    (fun e he => mul_nonneg hGain (planck_spectrum_nonneg hSource (zero_lt_one.trans_le he)))
    hInt hMom v d (fun g hg => ⟨hv g hg, (hadm g hg).2⟩)
    (fun g hg => (hadm g hg).1.le)
    (fun g hg => by rw [heq]; exact hOut g hg)
  simpa only [heq, d] using h

end Coelestis.MaterialsResponse