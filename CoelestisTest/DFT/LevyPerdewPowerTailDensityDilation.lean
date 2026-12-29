import Coelestis.DFT.LevyPerdewPowerTailDensityDilation

/-! The positive Lorentz profile has a noncompact inverse-square tail and a
nonzero dilation tangent at its center. -/

set_option autoImplicit false

namespace CoelestisTest.DFT

open MeasureTheory
open QM.ManyBody.CoordinateScaling
open Coelestis.DFT

private noncomputable def coord : Site 1 →L[ℝ] ℝ := ContinuousLinearMap.proj 0

private noncomputable def lorentz (x : Site 1) : ℝ := (1 + coord x ^ 2)⁻¹

private theorem coordNorm (x : Site 1) : ‖coord x‖ = ‖x‖ := by
  change ‖x 0‖ = ‖x‖
  refine le_antisymm (norm_le_pi_norm x 0) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 ?_)
  intro i
  fin_cases i
  exact le_rfl

private theorem lorentzSmooth : ContDiff ℝ 1 lorentz :=
  (contDiff_const.add (coord.contDiff.pow 2)).inv (fun x ↦ by positivity)

private theorem lorentzRadial (x : Site 1) :
    fderiv ℝ lorentz x x = -(2 * coord x ^ 2) / (1 + coord x ^ 2) ^ 2 := by
  have hBase : HasFDerivAt (fun y : Site 1 ↦ 1 + coord y ^ 2)
      ((2 * coord x) • coord) x := by
    simpa only [show (2 - 1 : ℕ) = 1 by norm_num, pow_one, nsmul_eq_mul, Nat.cast_ofNat] using
      ((coord.hasFDerivAt (x := x)).pow 2).const_add 1
  have hInv : HasFDerivAt lorentz ((-((1 + coord x ^ 2) ^ 2)⁻¹) • ((2 * coord x) • coord)) x :=
    (hasDerivAt_inv (show (1 + coord x ^ 2 : ℝ) ≠ 0 by positivity)).comp_hasFDerivAt x hBase
  rw [hInv.fderiv]
  simp only [smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

private theorem lorentzTail (x : Site 1) :
    ‖lorentz x‖ + ‖fderiv ℝ lorentz x x‖ ≤ 6 * (1 + ‖x‖) ^ (-(2 : ℝ)) := by
  have hR := rpow_neg_one_add_norm_sq_le (coord x) (show (0 : ℝ) < 2 by norm_num)
  have hBase : lorentz x ≤ 2 * (1 + ‖x‖) ^ (-(2 : ℝ)) := by
    have hSq : ‖coord x‖ ^ 2 = coord x ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    rw [show -(2 : ℝ) / 2 = -1 by norm_num, show (2 : ℝ) / 2 = 1 by norm_num,
      Real.rpow_neg_one, Real.rpow_one, hSq, coordNorm] at hR
    exact hR
  have hPos : 0 < 1 + coord x ^ 2 := by positivity
  have hρPos : 0 < lorentz x := inv_pos.mpr hPos
  have hRad : ‖fderiv ℝ lorentz x x‖ ≤ 2 * lorentz x := by
    rw [lorentzRadial, norm_div, norm_neg, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * coord x ^ 2),
      Real.norm_of_nonneg (by positivity : 0 ≤ (1 + coord x ^ 2) ^ 2)]
    calc
      _ ≤ 2 * (1 + coord x ^ 2) / (1 + coord x ^ 2) ^ 2 := by
        gcongr
        linarith
      _ = _ := by unfold lorentz; field_simp
  rw [Real.norm_of_nonneg hρPos.le]
  linarith only [hBase, hRad]

private theorem lorentzNotCompact : ¬ HasCompactSupport lorentz := by
  intro hSupp
  obtain ⟨R, hR, hBound⟩ :=
    (show IsCompact (tsupport lorentz) from hSupp).isBounded.exists_pos_norm_le
  let x : Site 1 := fun _ ↦ R + 1
  have hx : x ∈ tsupport lorentz := subset_closure (show lorentz x ≠ 0 by unfold lorentz; positivity)
  have h := hBound x hx
  rw [← coordNorm x] at h
  change ‖R + 1‖ ≤ R at h
  rw [Real.norm_of_nonneg (by linarith)] at h
  linarith

example : ¬ HasCompactSupport lorentz ∧ densityDilationTangent lorentz 0 = 1 ∧
    ∃ (u : ℝ → (Site 1 →₁[volume] ℝ))
      (hTangent : Integrable (densityDilationTangent lorentz)),
      (∀ γ : ℝ, 0 < γ → ⇑(u γ) =ᵐ[volume] scaleDensity γ lorentz) ∧
        HasDerivAt u (hTangent.toL1 (densityDilationTangent lorentz)) 1 := by
  refine ⟨lorentzNotCompact, ?_, ?_⟩
  · norm_num [densityDilationTangent, lorentz]
  · exact exists_scaleDensity_hasDerivAt_L1_of_power_tail lorentz 2 6
      lorentzSmooth (by norm_num) (by norm_num) lorentzTail

end CoelestisTest.DFT
