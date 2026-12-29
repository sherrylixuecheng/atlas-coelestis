import Coelestis.DFT.LevyPerdewDensityVariation
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Calculus.MeanValue

/-!
# DF-22 · Density dilation with integrable power tails

A C¹ density on the finite-dimensional coordinate space has an L¹
dilation derivative when the density and its derivative in the radial
direction are bounded by a common power tail of exponent above the
dimension. A half-scale copy of the integrable weight bounds the
difference quotients uniformly for scales close to one. This supplies
DF-37's domination and a realized L¹ curve for positive scales, including
for noncompact densities. No energy functional derivative or
representability hypothesis is needed for the density-curve result.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.DFT

open Filter MeasureTheory Set
open scoped Topology
open QM.ManyBody.CoordinateScaling

variable {d : ℕ}

private theorem integrable_powerTail (p : ℝ) (hp : (d : ℝ) < p) :
    Integrable (fun x : Site d ↦ (1 + ‖x‖) ^ (-p)) := by
  apply integrable_one_add_norm (μ := volume)
  simpa only [Module.finrank_fin_fun] using hp

/-- Power decay above the spatial dimension for the density and its radial
derivative supplies the dominated-slope criterion. -/
theorem densityDilationRegularity_of_power_tail (ρ : Site d → ℝ) (p C : ℝ)
    (hρ : ContDiff ℝ 1 ρ) (hp : (d : ℝ) < p) (hC : 0 ≤ C)
    (hTail : ∀ x, ‖ρ x‖ + ‖fderiv ℝ ρ x x‖ ≤ C * (1 + ‖x‖) ^ (-p)) :
    DensityDilationRegularity ρ := by
  let W (x : Site d) : ℝ := (1 + ‖x‖) ^ (-p)
  let I := Icc (1 / 2 : ℝ) 2
  let P : ℝ := 2 ^ d
  have hW : Integrable W := integrable_powerTail p hp
  have hNonneg (x : Site d) : 0 ≤ W x := Real.rpow_nonneg (by positivity) _
  have hWScale : Integrable (fun x : Site d ↦ W ((1 / 2 : ℝ) • x)) :=
    hW.comp_smul (by norm_num)
  have hRho (x : Site d) : ‖ρ x‖ ≤ C * W x :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hTail x)
  have hRadial (x : Site d) : ‖fderiv ℝ ρ x x‖ ≤ C * W x :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hTail x)
  have hDiff := hρ.differentiable one_ne_zero
  have hTan : Integrable (densityDilationTangent ρ) := by
    have hCont : Continuous (densityDilationTangent ρ) :=
      (continuous_const.mul hρ.continuous).add
        ((hρ.continuous_fderiv one_ne_zero).clm_apply continuous_id)
    refine (hW.const_mul (((d : ℝ) + 1) * C)).mono' hCont.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x => by
      change ‖(d : ℝ) * ρ x + fderiv ℝ ρ x x‖ ≤ ((d : ℝ) + 1) * C * W x
      calc
        _ ≤ (d : ℝ) * ‖ρ x‖ + ‖fderiv ℝ ρ x x‖ := by
          simpa only [norm_mul, Real.norm_natCast] using norm_add_le ((d : ℝ) * ρ x) _
        _ ≤ (d : ℝ) * (C * W x) + C * W x :=
          add_le_add (mul_le_mul_of_nonneg_left (hRho x) (Nat.cast_nonneg d)) (hRadial x)
        _ = _ := by ring
  let D (x : Site d) (s : ℝ) :=
    (d : ℝ) * s ^ (d - 1) * ρ (s • x) + s ^ d * fderiv ℝ ρ (s • x) x
  have hDeriv (x : Site d) (s : ℝ) :
      HasDerivAt (fun γ ↦ scaleDensity γ ρ x) (D x s) s := by
    have hLine : HasDerivAt (fun γ : ℝ ↦ γ • x) x s := by
      simpa using (hasDerivAt_id s).smul_const x
    exact (hasDerivAt_pow d s).mul ((hDiff (s • x)).hasFDerivAt.comp_hasDerivAt s hLine)
  let K := ((d : ℝ) + 2) * P * C
  have hK : 0 ≤ K := by dsimp [K, P]; positivity
  have hBound (x : Site d) (s : ℝ) (hs : s ∈ I) :
      ‖D x s‖ ≤ K * W ((1 / 2 : ℝ) • x) := by
    have hsLower : (1 / 2 : ℝ) ≤ s := hs.1
    have hsPos : 0 < s := lt_of_lt_of_le (by norm_num) hsLower
    have hsUpper : s ≤ 2 := hs.2
    have hBase : 1 + ‖(1 / 2 : ℝ) • x‖ ≤ 1 + ‖s • x‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hsPos.le,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hsLower (norm_nonneg x))
    have hWeight : W (s • x) ≤ W ((1 / 2 : ℝ) • x) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hBase
        (neg_nonpos.mpr ((Nat.cast_nonneg d).trans hp.le))
    have hRhoBound := (hRho (s • x)).trans (mul_le_mul_of_nonneg_left hWeight hC)
    have hRadBound := (hRadial (s • x)).trans (mul_le_mul_of_nonneg_left hWeight hC)
    have hPow : s ^ d ≤ P := pow_le_pow_left₀ hsPos.le hsUpper d
    have hPowPrev : s ^ (d - 1) ≤ P :=
      (pow_le_pow_left₀ hsPos.le hsUpper (d - 1)).trans
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.sub_le d 1))
    have hInv : s⁻¹ ≤ 2 := by
      rw [← one_div, div_le_iff₀ hsPos]
      linarith
    have hRadEq : fderiv ℝ ρ (s • x) x = s⁻¹ * fderiv ℝ ρ (s • x) (s • x) := by
      rw [map_smul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hsPos.ne', one_mul]
    have hDNorm : ‖fderiv ℝ ρ (s • x) x‖ ≤ 2 * (C * W ((1 / 2 : ℝ) • x)) := by
      rw [hRadEq, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hsPos.le)]
      exact mul_le_mul hInv hRadBound (norm_nonneg _) (by norm_num)
    calc
      ‖D x s‖ ≤ (d : ℝ) * s ^ (d - 1) * ‖ρ (s • x)‖ + s ^ d * ‖fderiv ℝ ρ (s • x) x‖ := by
        simpa only [D, norm_mul, Real.norm_natCast, Real.norm_of_nonneg (pow_nonneg hsPos.le _)]
          using norm_add_le ((d : ℝ) * s ^ (d - 1) * ρ (s • x)) (s ^ d * fderiv ℝ ρ (s • x) x)
      _ ≤ (d : ℝ) * P * (C * W ((1 / 2 : ℝ) • x)) +
          P * (2 * (C * W ((1 / 2 : ℝ) • x))) :=
        add_le_add
          (mul_le_mul (mul_le_mul_of_nonneg_left hPowPrev (Nat.cast_nonneg d))
            hRhoBound (norm_nonneg _) (by dsimp [P]; positivity))
          (mul_le_mul hPow hDNorm (norm_nonneg _) (by dsimp [P]; positivity))
      _ = _ := by dsimp only [K]; ring
  refine ⟨Filter.Eventually.of_forall hDiff, hTan,
    (fun x ↦ K * W ((1 / 2 : ℝ) • x)), hWScale.const_mul K, ?_⟩
  have hOne : (1 : ℝ) ∈ I := by norm_num [I]
  have hNearFull : ∀ᶠ γ : ℝ in 𝓝 1, γ ∈ I :=
    Icc_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [hNearFull.filter_mono nhdsWithin_le_nhds] with γ hγ
  exact Filter.Eventually.of_forall fun x => by
    have hDiffBound : ‖scaleDensity γ ρ x - scaleDensity 1 ρ x‖ ≤
        (K * W ((1 / 2 : ℝ) • x)) * ‖γ - 1‖ :=
      (convex_Icc (1 / 2 : ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s _ ↦ (hDeriv x s).hasDerivWithinAt) (fun s hs ↦ hBound x s hs) hOne hγ
    by_cases hγOne : γ = 1
    · simpa [hγOne] using mul_nonneg hK (hNonneg ((1 / 2 : ℝ) • x))
    have hNorm : ‖γ - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hγOne)
    rw [slope_def_module, norm_smul, norm_inv]
    calc
      _ ≤ ‖γ - 1‖⁻¹ * ((K * W ((1 / 2 : ℝ) • x)) * ‖γ - 1‖) :=
        mul_le_mul_of_nonneg_left hDiffBound (inv_nonneg.mpr (norm_nonneg _))
      _ = _ := by field_simp

/-- The positive-scale densities with integrable power tails have a realized L¹
curve with the usual dilation tangent at unit scale. -/
theorem exists_scaleDensity_hasDerivAt_L1_of_power_tail (ρ : Site d → ℝ) (p C : ℝ)
    (hρ : ContDiff ℝ 1 ρ) (hp : (d : ℝ) < p) (hC : 0 ≤ C)
    (hTail : ∀ x, ‖ρ x‖ + ‖fderiv ℝ ρ x x‖ ≤ C * (1 + ‖x‖) ^ (-p)) :
    ∃ (u : ℝ → (Site d →₁[volume] ℝ))
      (hTangent : Integrable (densityDilationTangent ρ)),
      (∀ γ : ℝ, 0 < γ → ⇑(u γ) =ᵐ[volume] scaleDensity γ ρ) ∧
        HasDerivAt u (hTangent.toL1 (densityDilationTangent ρ)) 1 := by
  have hReg := densityDilationRegularity_of_power_tail ρ p C hρ hp hC hTail
  have hRhoInt : Integrable ρ := ((integrable_powerTail p hp).const_mul C).mono'
    hρ.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (le_add_of_nonneg_right (norm_nonneg _)).trans (hTail x))
  have hScaleInt (γ : ℝ) (hγ : 0 < γ) : Integrable (scaleDensity γ ρ) :=
    (hRhoInt.comp_smul hγ.ne').const_mul (γ ^ d)
  let u (γ : ℝ) : Site d →₁[volume] ℝ :=
    if hγ : 0 < γ then (hScaleInt γ hγ).toL1 (scaleDensity γ ρ) else 0
  have hRep (γ : ℝ) (hγ : 0 < γ) : ⇑(u γ) =ᵐ[volume] scaleDensity γ ρ := by
    simpa only [u, dite_eq_left hγ] using (hScaleInt γ hγ).coeFn_toL1
  refine ⟨u, hReg.tangent_integrable, hRep, scaleDensity_hasDerivAt_L1 ρ u hReg ?_⟩
  filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with γ hγ
  exact hRep γ hγ

end Coelestis.DFT
