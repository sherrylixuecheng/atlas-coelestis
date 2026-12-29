import Coelestis.Astrophysics.BondiTransonicProfiles
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# AC-46 · Inner free fall on the selected polytropic Bondi branch

Assume the normalized critical Bondi branch of a steady spherical Newtonian
flow, with 1 < γ < 5/3 and radius measured in sonic-radius units. The inner
root is supersonic. The separated Bernoulli equation gives the leading
Mach power law after multiplication by the appropriately scaled radius.
The enthalpy term is negligible relative to the point-mass potential, and
the speed in sonic-speed units has the free-fall coefficient two.
The endpoint γ = 5/3 and continuation at radius zero are separate problems.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.Astrophysics

/-- The inner Mach number diverges with a fixed exponent and coefficient. -/
theorem bondi_polytropic_inner_mach (γ : ℝ) (m : ℝ → ℝ)
    (hγ₁ : 1 < γ) (hγ₂ : γ < 5 / 3)
    (hm : ∀ x, 0 < x → IsBondiPolytropicProfileAt γ x (m x)) :
    Tendsto m (𝓝[>] 0) atTop ∧
      Tendsto (fun x : ℝ => x ^ ((5 - 3 * γ) / 4) * m x) (𝓝[>] 0)
        (𝓝 ((4 : ℝ) ^ ((γ + 1) / 4))) := by
  let b := bondiPolytropicExponent γ
  let a := 2 - b
  let d := 1 - 2 * b
  have hγp : 0 < γ + 1 := by linarith
  have hb : 0 < b := div_pos (by linarith) hγp
  have hbHalf : b < 1 / 2 := (div_lt_iff₀ hγp).mpr (by linarith)
  have ha : 0 < a := by dsimp [a]; linarith
  have hd : 0 < d := by dsimp [d]; linarith
  have hNear : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hId : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hRadiusPower : Tendsto (fun x : ℝ => x ^ d) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow hd.ne'] using
      (Real.continuousAt_rpow_const 0 d (Or.inr hd.le)).tendsto.comp hId
  have hSmall : Tendsto (fun x : ℝ => x ^ d * m x ^ (-b)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero'
      (hNear.mono fun x hx => mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg
        (hm x hx.1).1.le _)) ?_ hRadiusPower
    filter_upwards [hNear] with x hx
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.rpow_le_one_of_one_le_of_nonpos ((hm x hx.1).2.2.1 hx.2).le (neg_nonpos.mpr hb.le))
      (Real.rpow_nonneg hx.1.le d)
  have hScaled : Tendsto (fun x : ℝ => x ^ d * m x ^ a) (𝓝[>] 0) (𝓝 4) := by
    have hNum : Tendsto (fun x : ℝ => 2 * b + d * x - (a / 2) * (x ^ d * m x ^ (-b)))
        (𝓝[>] 0) (𝓝 (2 * b)) := by
      simpa using ((hId.const_mul d).const_add (2 * b)).sub (hSmall.const_mul (a / 2))
    have hCoeff : 2 * b / (b / 2) = 4 := by
      field_simp [hb.ne']
      norm_num
    rw [← hCoeff]
    refine (hNum.div_const (b / 2)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have h := congrArg (fun y : ℝ => x ^ d * y) (hm x hx).2.1
    change x ^ d * (b / (a + b) * m x ^ a + a / (a + b) * m x ^ (-b)) =
      x ^ d * (d / (2 * b + d) * x ^ (2 * b) + 2 * b / (2 * b + d) * x ^ (-d)) at h
    have hAux : a + b = 2 := by dsimp [a]; ring
    have hSum : 2 * b + d = 1 := by dsimp [d]; ring
    have hX : x ^ d * x ^ (2 * b) = x := by
      rw [← Real.rpow_add hx, add_comm d, hSum, Real.rpow_one]
    have hOne : x ^ d * x ^ (-d) = 1 := by
      rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
    simp only [hAux, hSum, div_one, mul_add] at h
    rw [mul_left_comm (x ^ d) d,
      mul_left_comm (x ^ d) (2 * b), hX, hOne, mul_one] at h
    apply (div_eq_iff (ne_of_gt (half_pos hb))).2
    linear_combination -h
  have hInv : Tendsto (fun x : ℝ => x ^ (-d)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos hd)
  have hLower : ∀ᶠ x : ℝ in 𝓝[>] 0, 1 ≤ x ^ d * m x ^ a :=
    (hScaled.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 4))).mono fun _ h => h.le
  have hPowerTop : Tendsto (fun x : ℝ => m x ^ a) (𝓝[>] 0) atTop := by
    apply tendsto_atTop_mono' _ ?_ hInv
    filter_upwards [self_mem_nhdsWithin, hLower] with x (hx : 0 < x) hxLower
    have h := mul_le_mul_of_nonneg_right hxLower (Real.rpow_nonneg hx.le (-d))
    rwa [one_mul, mul_right_comm, ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, one_mul] at h
  have hExp : d / a = (5 - 3 * γ) / 4 ∧ 1 / a = (γ + 1) / 4 := by
    dsimp [d, a, b, bondiPolytropicExponent]
    constructor <;> field_simp [hγp.ne'] <;> ring
  constructor
  · refine ((tendsto_rpow_atTop (one_div_pos.mpr ha)).comp hPowerTop).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    change (m x ^ a) ^ (1 / a) = m x
    rw [← Real.rpow_mul (hm x hx).1.le, mul_one_div_cancel ha.ne', Real.rpow_one]
  · rw [← hExp.1, ← hExp.2]
    have h := (Real.continuousAt_rpow_const 4 (1 / a) (Or.inr (one_div_pos.mpr ha).le)).tendsto.comp
      hScaled
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    change (x ^ d * m x ^ a) ^ (1 / a) = x ^ (d / a) * m x
    rw [Real.mul_rpow (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg (hm x hx).1.le _),
      ← Real.rpow_mul hx.le, ← Real.rpow_mul (hm x hx).1.le, mul_one_div_cancel ha.ne',
      Real.rpow_one, mul_one_div]

/-- The squared sound-speed ratio is negligible on the inverse-radius scale,
and the normalized inward velocity approaches free fall on the square-root scale. -/
theorem bondi_polytropic_inner_sound_and_speed (γ : ℝ) (m : ℝ → ℝ)
    (hγ₁ : 1 < γ) (hγ₂ : γ < 5 / 3)
    (hm : ∀ x, 0 < x → IsBondiPolytropicProfileAt γ x (m x)) :
    Tendsto (fun x : ℝ => x * (m x * x ^ 2) ^ (-bondiPolytropicExponent γ))
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun x : ℝ =>
      Real.sqrt x * m x * Real.sqrt ((m x * x ^ 2) ^ (-bondiPolytropicExponent γ)))
      (𝓝[>] 0) (𝓝 2) := by
  let A := 1 / (γ - 1)
  let C := A - 3 / 2
  let S (x : ℝ) := (m x * x ^ 2) ^ (-bondiPolytropicExponent γ)
  have hAPos : 0 < A := div_pos one_pos (sub_pos.mpr hγ₁)
  have hId : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hBern (x : ℝ) (hx : 0 < x) :
      (x * S x) * (m x ^ 2 / 2 + A) = C * x + 2 := by
    have h := congrArg (fun r : ℝ => x * r) (bondi_polytropic_mach_bernoulli γ x (m x) hγ₁ hx (hm x hx))
    change x * (S x * (m x ^ 2 / 2 + A)) = x * (C + 2 / x) at h
    simp only [mul_add] at h
    rw [show x * (2 / x) = 2 by field_simp] at h
    linear_combination h
  have hMTop := (bondi_polytropic_inner_mach γ m hγ₁ hγ₂ hm).1
  have hSquaredTop : Tendsto (fun x : ℝ => (m x) ^ 2) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hMTop
  have hDen : Tendsto (fun x : ℝ => m x ^ 2 / 2 + A) (𝓝[>] 0) atTop := by
    have hHalf := (tendsto_const_mul_atTop_of_pos
      (show 0 < (1 / 2 : ℝ) by norm_num)).2 hSquaredTop
    simpa only [one_div_mul_eq_div] using tendsto_atTop_add_const_right _ A hHalf
  have hNum : Tendsto (fun x : ℝ => C * x + 2) (𝓝[>] 0) (𝓝 2) := by
    simpa using (hId.const_mul C).add_const 2
  have hSound : Tendsto (fun x : ℝ => x * S x) (𝓝[>] 0) (𝓝 0) := by
    have hQuot : Tendsto (fun x : ℝ => (C * x + 2) / (m x ^ 2 / 2 + A)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply] using hNum.mul hDen.inv_tendsto_atTop
    refine hQuot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hPos : 0 < m x ^ 2 / 2 + A := by positivity
    exact ((eq_div_iff hPos.ne').2 (hBern x hx)).symm
  refine ⟨hSound, ?_⟩
  have hSpeedSq : Tendsto (fun x : ℝ => x * m x ^ 2 * S x) (𝓝[>] 0) (𝓝 4) := by
    have hForm : Tendsto (fun x : ℝ => 4 + 2 * C * x - 2 * A * (x * S x)) (𝓝[>] 0) (𝓝 4) := by
      simpa using ((hId.const_mul (2 * C)).const_add (4 : ℝ)).sub (hSound.const_mul (2 * A))
    refine hForm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    linear_combination -2 * hBern x hx
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hSpeedSq
  have hfour : Real.sqrt (4 : ℝ) = 2 := by norm_num
  rw [hfour] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  change Real.sqrt (x * m x ^ 2 * S x) = Real.sqrt x * m x * Real.sqrt (S x)
  rw [Real.sqrt_mul (mul_nonneg hx.le (sq_nonneg (m x))), Real.sqrt_mul hx.le,
    Real.sqrt_sq (hm x hx).1.le]

end Coelestis.Astrophysics
