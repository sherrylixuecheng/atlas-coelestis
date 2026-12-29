import Coelestis.Astrophysics.BondiTransonicProfiles

/-!
# AC-16 · Far field of the selected polytropic Bondi branch

For 1 < γ < 5/3, the normalized Bernoulli relation determines x² times
the Mach number by a positive real power. The outer branch is subsonic,
which bounds the rescaled Mach number and shows that Mach tends to zero.
The same relation gives the exact inverse-square Mach coefficient and
the limiting squared sound-speed ratio relative to the sonic point.

This concerns the selected normalized steady spherical branch. It does
not construct differentiable physical fields at all radii or prove existence
for the time-dependent hydrodynamic equations.
Source: Bondi (1952), DOI 10.1093/mnras/112.2.195.
Catalogue id: AC-16. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Astrophysics

open Filter
open scoped Topology


private theorem bondi_polytropic_energy_level {γ : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 5 / 3) :
    0 < 1 / (γ - 1) - 3 / 2 := by
  have hp := sub_pos.mpr hγ₁
  apply sub_pos.mpr
  exact (lt_div_iff₀ hp).mpr (by linarith)

private theorem bondi_polytropic_exponent_positive {γ : ℝ} (hγ : 1 < γ) :
    0 < bondiPolytropicExponent γ := by
  unfold bondiPolytropicExponent
  exact div_pos (by linarith) (by linarith)

/-- The polytropic Bernoulli relation gives an explicit power for the rescaled Mach number. -/
theorem bondi_polytropic_radiusSq_mach {γ x m : ℝ}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 5 / 3) (hx : 0 < x)
    (hm : IsBondiPolytropicProfileAt γ x m) :
    x ^ 2 * m =
      ((m ^ 2 / 2 + 1 / (γ - 1)) / (1 / (γ - 1) - 3 / 2 + 2 / x)) ^
        (1 / bondiPolytropicExponent γ) := by
  let b := bondiPolytropicExponent γ
  let Y := m * x ^ 2
  let K := m ^ 2 / 2 + 1 / (γ - 1)
  let B := 1 / (γ - 1) - 3 / 2 + 2 / x
  have hM : IsBondiPolytropicMach γ x m := hm
  have hY : 0 < Y := mul_pos hM.1 (sq_pos_of_pos hx)
  have hb : 0 < b := bondi_polytropic_exponent_positive hγ₁
  have hB : 0 < B := add_pos (bondi_polytropic_energy_level hγ₁ hγ₂) (by positivity)
  have hBern : Y ^ (-b) * K = B := bondi_polytropic_mach_bernoulli γ x m hγ₁ hx hM
  have hPower : Y ^ b = K / B := by
    apply (eq_div_iff hB.ne').2
    rw [← hBern, ← mul_assoc, ← Real.rpow_add hY, add_neg_cancel, Real.rpow_zero, one_mul]
  change x ^ 2 * m = (K / B) ^ (1 / b)
  rw [mul_comm (x ^ 2) m, ← hPower, ← Real.rpow_mul hY.le,
    show b * (1 / b) = 1 by field_simp [hb.ne'], Real.rpow_one]

/-- On the selected outer branch the Mach number has an inverse-square leading term. -/
theorem bondi_polytropic_far_mach (γ : ℝ) (m : ℝ → ℝ)
    (hγ₁ : 1 < γ) (hγ₂ : γ < 5 / 3)
    (hm : ∀ x, 0 < x → IsBondiPolytropicProfileAt γ x (m x)) :
    Tendsto m atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ => x ^ 2 * m x) atTop
        (𝓝 ((2 / (5 - 3 * γ)) ^ (1 / bondiPolytropicExponent γ))) := by
  let A : ℝ := 1 / (γ - 1)
  let C : ℝ := A - 3 / 2
  let e : ℝ := 1 / bondiPolytropicExponent γ
  have hA : 0 < A := div_pos one_pos (sub_pos.mpr hγ₁)
  have hC : 0 < C := bondi_polytropic_energy_level hγ₁ hγ₂
  have he : 0 < e := div_pos one_pos (bondi_polytropic_exponent_positive hγ₁)
  have hinv := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have hOuter : ∀ᶠ x : ℝ in atTop, 1 < x := eventually_gt_atTop 1
  have hDecay : Tendsto (fun x : ℝ => ((1 / 2 + A) / C) ^ e * (x⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow two_ne_zero, mul_zero] using
      (hinv.pow 2).const_mul (((1 / 2 + A) / C) ^ e)
  have hMach : Tendsto m atTop (𝓝 0) := by
    refine squeeze_zero' (hOuter.mono fun x hx => (hm x (one_pos.trans hx)).1.le) ?_ hDecay
    filter_upwards [hOuter] with x hx
    have hx₀ : 0 < x := one_pos.trans hx
    have hProfile := hm x hx₀
    have hSq : m x ^ 2 ≤ (1 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hProfile.1.le (hProfile.2.2.2.1 hx).le 2
    have hDen : 0 < C + 2 / x := add_pos hC (by positivity)
    have hRatio : (m x ^ 2 / 2 + A) / (C + 2 / x) ≤ (1 / 2 + A) / C := by
      calc
        _ ≤ (1 / 2 + A) / (C + 2 / x) :=
          div_le_div_of_nonneg_right (by nlinarith only [hSq]) hDen.le
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hC
          (le_add_of_nonneg_right (by positivity))
    have hBound : x ^ 2 * m x ≤ ((1 / 2 + A) / C) ^ e := by
      rw [bondi_polytropic_radiusSq_mach hγ₁ hγ₂ hx₀ hProfile]
      exact Real.rpow_le_rpow (by positivity) hRatio he.le
    have hDiv := (le_div_iff₀ (sq_pos_of_pos hx₀)).2
      (show m x * x ^ 2 ≤ ((1 / 2 + A) / C) ^ e by simpa only [mul_comm] using hBound)
    simpa only [div_eq_mul_inv, inv_pow] using hDiv
  refine ⟨hMach, ?_⟩
  have hNum : Tendsto (fun x : ℝ => m x ^ 2 / 2 + A) atTop (𝓝 A) := by
    simpa only [zero_pow two_ne_zero, zero_div, zero_add] using
      ((hMach.pow 2).div_const 2).add_const A
  have hDen : Tendsto (fun x : ℝ => C + (2 : ℝ) / x) atTop (𝓝 C) := by
    simpa only [div_eq_mul_inv, mul_zero, add_zero] using (hinv.const_mul (2 : ℝ)).const_add C
  have hRatio := hNum.div hDen hC.ne'
  have hCoeff : A / C = 2 / (5 - 3 * γ) := by
    apply (div_eq_div_iff hC.ne' (show 0 < 5 - 3 * γ by linarith).ne').2
    dsimp only [A, C]
    field_simp [(sub_pos.mpr hγ₁).ne'] <;> ring
  have hPower : Tendsto (fun x : ℝ => ((m x ^ 2 / 2 + A) / (C + 2 / x)) ^ e)
      atTop (𝓝 ((A / C) ^ e)) := by
    exact (Real.continuousAt_rpow_const
      (A / C) e (Or.inl (div_pos hA hC).ne')).tendsto.comp hRatio
  rw [hCoeff] at hPower
  apply hPower.congr'
  filter_upwards [hOuter] with x hx
  exact (bondi_polytropic_radiusSq_mach hγ₁ hγ₂ (one_pos.trans hx)
    (hm x (one_pos.trans hx))).symm

/-- The squared sound speed divided by its sonic value matches the Bernoulli far-field ratio. -/
theorem bondi_polytropic_far_soundSq_ratio (γ : ℝ) (m : ℝ → ℝ)
    (hγ₁ : 1 < γ) (hγ₂ : γ < 5 / 3)
    (hm : ∀ x, 0 < x → IsBondiPolytropicProfileAt γ x (m x)) :
    Tendsto (fun x : ℝ => (m x * x ^ 2) ^ (-bondiPolytropicExponent γ)) atTop
      (𝓝 ((5 - 3 * γ) / 2)) := by
  let A : ℝ := 1 / (γ - 1)
  let C : ℝ := A - 3 / 2
  have hA : 0 < A := div_pos one_pos (sub_pos.mpr hγ₁)
  have hMach := (bondi_polytropic_far_mach γ m hγ₁ hγ₂ hm).1
  have hNum : Tendsto (fun x : ℝ => C + (2 : ℝ) / x) atTop (𝓝 C) := by
    simpa only [div_eq_mul_inv, mul_zero, add_zero] using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (2 : ℝ)).const_add C
  have hDen : Tendsto (fun x : ℝ => m x ^ 2 / 2 + A) atTop (𝓝 A) := by
    simpa only [zero_pow two_ne_zero, zero_div, zero_add] using
      ((hMach.pow 2).div_const 2).add_const A
  have hCoeff : C / A = (5 - 3 * γ) / 2 := by
    dsimp only [C, A]
    field_simp [(sub_pos.mpr hγ₁).ne'] <;> ring
  have hRat := hNum.div hDen hA.ne'
  rw [hCoeff] at hRat
  refine hRat.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hBern := bondi_polytropic_mach_bernoulli γ x (m x) hγ₁ hx (hm x hx)
  have hPos : 0 < m x ^ 2 / 2 + A := by positivity
  apply (div_eq_iff hPos.ne').2
  exact hBern.symm

end Coelestis.Astrophysics
