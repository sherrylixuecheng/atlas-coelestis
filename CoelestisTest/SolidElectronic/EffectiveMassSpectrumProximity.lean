import Coelestis.SolidElectronic.EffectiveMassSpectrumProximity
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! A scalar operator attains the residual bound. A constant nonzero Bloch
amplitude also supplies an actual L² quasimode in the window theorem. -/

set_option autoImplicit false

open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace

namespace CoelestisTest.SolidElectronic

open Coelestis.SolidElectronic

example :
    Metric.infDist (1 : ℝ) (spectrum ℝ (algebraMap ℝ (ℂ →L[ℂ] ℂ) 2)) = 1 := by
  let T := algebraMap ℝ (ℂ →L[ℂ] ℂ) 2
  have hT : IsSelfAdjoint T := IsSelfAdjoint.algebraMap _ (.all (2 : ℝ))
  have h := effective_mass_quasimode_spectrum_distance T hT 1 one_ne_zero 1
  have hAction : T 1 = (2 : ℂ) := by
    simp [T, Algebra.algebraMap_eq_smul_one, Complex.real_smul]
  have hBound : Metric.infDist (1 : ℝ) (spectrum ℝ T) ≤ 1 := by
    simpa [hAction, show (2 : ℂ) - 1 = 1 by norm_num] using h.1
  have hSpec : spectrum ℝ T = {(2 : ℝ)} := spectrum.scalar_eq (2 : ℝ)
  refine le_antisymm hBound ?_
  rw [hSpec, Metric.infDist_singleton]
  norm_num [Real.dist_eq]

example : Metric.infDist (0 : ℝ) (spectrum ℝ
    (0 : EffectiveMassWindowL2 1 →L[ℂ] EffectiveMassWindowL2 1)) = 0 := by
  let m : Measure ℝ := volume.restrict (Icc (-1 : ℝ) 1)
  let f : EffectiveMassWindowL2 1 := Lp.const 2 m (1 : ℂ)
  have hVol : m.real univ = 2 := by
    dsimp [m]
    rw [measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  have hf₀ : f ≠ 0 := by
    have hfpos : 0 < ‖f‖ := by
      change 0 < ‖Lp.const 2 m (1 : ℂ)‖
      rw [Lp.norm_const' _ _ _ (by norm_num) (by simp), hVol, norm_one, one_mul]
      exact Real.rpow_pos_of_pos (by norm_num) _
    exact norm_pos_iff.mp hfpos
  have hf : ⇑f =ᵐ[m] (fun _ : ℝ => ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ) := by
    simpa [f, Function.const_def, RCLike.inner_apply] using Lp.coeFn_const 2 m (1 : ℂ)
  have hGap : ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ p ∈ Icc (-δ) δ, ∀ v : ℂ,
      ⟪(1 : ℂ), v⟫_ℂ = 0 → 1 * ‖v‖ ≤ ‖(0 : ℂ →ₗ[ℂ] ℂ) v - (0 : ℂ) • v‖ := by
    intro δ hδ p hp v hv
    have hv' : v = 0 := by simpa [RCLike.inner_apply] using hv
    simp [hv']
  have hAction : ⇑((0 : EffectiveMassWindowL2 1 →L[ℂ] EffectiveMassWindowL2 1) f) =ᵐ[m]
      continuumEnvelopeAction (-1) 1 (envelopeDispersion 0 (iteratedDeriv 2 (fun _ : ℝ => 0) 0))
        (fun _ => 0) (fun _ => ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ) := by
    rw [zero_apply]
    filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := m)] with p hp
    simpa [continuumEnvelopeAction, envelopeDispersion] using hp
  have h := effective_mass_continuum_spectrum_distance
    (H := ℂ) (fun _ => 0) (fun _ _ => 0) (fun _ => 1) (fun _ _ => 1)
    (fun _ => 0) (fun _ => 0) 1 0 0 1 (by norm_num) (by simp) (by simp) (by norm_num)
    (fun _ => continuous_const) (fun _ => continuous_const) (by simp) (L := 0)
    (LipschitzWith.const' _) contDiff_const (by simp)
    (by simp) (by simp) (by simp) hGap (by simp) (by simp) (by simp)
    1 (by norm_num) 0 (by simp) f hf₀ hf hAction
  have hBound : Metric.infDist (0 : ℝ) (spectrum ℝ
      (0 : EffectiveMassWindowL2 1 →L[ℂ] EffectiveMassWindowL2 1)) ≤ 0 := by
    simpa using h.1
  exact le_antisymm hBound Metric.infDist_nonneg

end CoelestisTest.SolidElectronic
