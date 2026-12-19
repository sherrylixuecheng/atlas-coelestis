import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Spectral-window optimization of a radiative diode (MR-15)

Generation and dark saturation are Planck photon-number integrals above the
candidate band gap, up to a common finite spectral cutoff. Source and cell
temperatures are positive, and prefactors absorb geometric collection and
emission factors. On a closed positive band-gap window within that cutoff,
and a closed voltage window starting at zero, the joint maximum is attained.
A fixed positive incident power converts power to efficiency. The result
does not identify the optimizer numerically or take the unbounded spectral
and parameter limits.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set MeasureTheory

namespace Coelestis.MaterialsResponse

/-- Planck photon-number spectrum in units absorbing physical constants. -/
noncomputable def planckPhotonSpectrum (temperature energy : ℝ) : ℝ :=
  energy^2 / (Real.exp (energy / temperature) - 1)

/-- Reduced efficiency using above-gap source and dark photon numbers. -/
noncomputable def spectralWindowEfficiency (source cell cutoff gain emission incident : ℝ)
    (x : ℝ × ℝ) : ℝ :=
  let G := gain * (∫ e in x.1..cutoff, planckPhotonSpectrum source e)
  let D := emission * (∫ e in x.1..cutoff, planckPhotonSpectrum cell e)
  x.2 * (G - D * (Real.exp x.2 - 1)) / incident

/-- Existence of a joint band-gap and voltage maximizer with finite cutoffs. -/
theorem radiative_spectral_window_optimum (source cell cutoff gain emission incident lo hi vmax : ℝ)
    (hSource : 0 < source) (hCell : 0 < cell) (hLo : 0 < lo)
    (hGap : lo ≤ hi) (hCutoff : hi ≤ cutoff) (hV : 0 ≤ vmax) :
    ∃ x ∈ Icc lo hi ×ˢ Icc 0 vmax,
      IsMaxOn (spectralWindowEfficiency source cell cutoff gain emission incident)
        (Icc lo hi ×ˢ Icc 0 vmax) x := by
  have hIntegral (T : ℝ) (hT : 0 < T) :
      ContinuousOn (fun g => ∫ e in g..cutoff, planckPhotonSpectrum T e) (Icc lo hi) := by
    have hSpectrum : ContinuousOn (planckPhotonSpectrum T) (Icc lo cutoff) := by
      unfold planckPhotonSpectrum
      apply (continuousOn_id.pow 2).div
        ((Real.continuous_exp.comp (continuous_id.div_const T)).sub continuous_const).continuousOn
      intro e he
      exact sub_ne_zero.mpr (ne_of_gt (Real.one_lt_exp_iff.mpr (div_pos (hLo.trans_le he.1) hT)))
    have hInt : IntegrableOn (planckPhotonSpectrum T) (uIcc lo cutoff) :=
      (by simpa [uIcc_of_le (hGap.trans hCutoff)] using hSpectrum.integrableOn_compact isCompact_Icc)
    have hCont := intervalIntegral.continuousOn_primitive_interval_left hInt
    rw [uIcc_of_le (hGap.trans hCutoff)] at hCont
    exact hCont.mono (Icc_subset_Icc_right hCutoff)
  apply (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ((nonempty_Icc.mpr hGap).prod (nonempty_Icc.mpr hV))
  let S := Icc lo hi ×ˢ Icc (0 : ℝ) vmax
  have hG : ContinuousOn (fun x : ℝ × ℝ => ∫ e in x.1..cutoff, planckPhotonSpectrum source e) S :=
    (hIntegral source hSource).comp continuousOn_fst (fun _ hx => hx.1)
  have hD : ContinuousOn (fun x : ℝ × ℝ => ∫ e in x.1..cutoff, planckPhotonSpectrum cell e) S :=
    (hIntegral cell hCell).comp continuousOn_fst (fun _ hx => hx.1)
  have hExp : ContinuousOn (fun x : ℝ × ℝ => Real.exp x.2 - 1) S :=
    ((Real.continuous_exp.comp continuous_snd).sub continuous_const).continuousOn
  exact (continuousOn_snd.mul ((hG.const_mul gain).sub ((hD.const_mul emission).mul hExp))).div_const incident

end Coelestis.MaterialsResponse
