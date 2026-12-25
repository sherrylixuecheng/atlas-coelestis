import Coelestis.Astrophysics.BondiPolytropicSonicSlope

/-! # AC-16 · Sonic slope on explicit potentials

Witness (W) for `bondi_selected_sonic_slope`: `F y = (y - 1)²/2` with `u = 1`,
`H y = (1/y - 1)²/2` with the non-constant `v y = 1/y³`, and the selected branch `M x = 1/x`.
These satisfy `F (M x) = H x`, positivity and the ordering on both sides of the sonic point.

Known answers (K): the theorem then gives `M'(1) = -√(v 1 / u 1) = -1`, the derivative of
`1/x` at `1`; and for `γ = 4/3` the polytropic slope is `-√((5 - 3γ)/2) = -√(1/2)`.
-/

open Coelestis.Astrophysics

-- Witness and known answer: the selected root `1/x` has sonic slope `-1`.
example : HasDerivAt (fun x : ℝ => x⁻¹) (-1) 1 := by
  have hF : ∀ y : ℝ, 0 < y →
      HasDerivAt (fun y : ℝ => (y - 1) ^ 2 / 2) ((y - 1) * (fun _ : ℝ => (1 : ℝ)) y) y := by
    intro y _
    have h := ((hasDerivAt_id y).sub_const 1).pow 2 |>.div_const 2
    exact h.congr_deriv (by simp only [id]; ring)
  have hH : ∀ y : ℝ, 0 < y →
      HasDerivAt (fun y : ℝ => (y⁻¹ - 1) ^ 2 / 2) ((y - 1) * (fun y : ℝ => 1 / y ^ 3) y) y := by
    intro y hy
    have h := ((hasDerivAt_inv hy.ne').sub_const 1).pow 2 |>.div_const 2
    have hy0 : y ≠ 0 := hy.ne'
    refine h.congr_deriv ?_
    have hinv : y * y⁻¹ = 1 := mul_inv_cancel₀ hy0
    simp only [one_div]
    linear_combination (-(y⁻¹) ^ 2) * hinv
  have hv : ContinuousAt (fun y : ℝ => 1 / y ^ 3) 1 := by
    exact (continuousAt_const.div (continuousAt_id.pow 3) (pow_ne_zero 3 one_ne_zero))
  have hM : ∀ x : ℝ, 0 < x → 0 < x⁻¹ ∧ (x⁻¹ - 1) ^ 2 / 2 = (x⁻¹ - 1) ^ 2 / 2 ∧
      (x < 1 → 1 < x⁻¹) ∧ (1 < x → x⁻¹ < 1) ∧ (x = 1 → x⁻¹ = 1) := by
    intro x hx
    refine ⟨inv_pos.mpr hx, rfl, fun h => one_lt_inv₀ hx |>.mpr h,
      fun h => inv_lt_one_of_one_lt₀ h, fun h => by simp [h]⟩
  have h := bondi_selected_sonic_slope (fun y => (y - 1) ^ 2 / 2) (fun y => (y⁻¹ - 1) ^ 2 / 2)
    (fun _ => 1) (fun y => 1 / y ^ 3) (fun x => x⁻¹) hF hH continuousAt_const hv
    (fun _ _ => one_pos) hM
  simpa using h

-- Known answer: the polytropic branch at `γ = 4/3` has slope `-√(1/2)`.
example : ∃ M : ℝ → ℝ, (∀ x, 0 < x → IsBondiPolytropicMach (4/3) x (M x)) ∧
    HasDerivAt M (-Real.sqrt (1/2)) 1 := by
  have hex (x : ℝ) : ∃ m, 0 < x → IsBondiPolytropicMach (4/3) x m := by
    by_cases hx : 0 < x
    · obtain ⟨m,hm,_⟩ := bondi_polytropic_mach_unique (4/3) x (by norm_num) (by norm_num) hx
      exact ⟨m,fun _ => hm⟩
    · exact ⟨1,fun h => (hx h).elim⟩
  choose M hM using hex
  refine ⟨M,hM,?_⟩
  convert bondi_polytropic_sonic_derivative (4/3) (by norm_num) (by norm_num) M hM using 1
  norm_num
