import Mathlib

/-!
# CD-14 · Half-integer Berry flux of a massive Dirac cone

For the isotropic massive Dirac cone, the radial Berry curvature
density includes the polar factor r and uses the convention in
which positive mass yields positive flux. The angular 2π factor
cancels the Chern normalization. Integrating the radial density over
a disk gives half the signed mass times the finite-radius correction,
and its limit is half the sign of the mass. Relating each valley
model to the lattice Berry integral is separate.
-/

set_option autoImplicit false
open Filter MeasureTheory Set intervalIntegral
open scoped Topology

namespace Coelestis.CondensedMatter

noncomputable def diracConeRadialBerry (m r : ℝ) : ℝ :=
  m * r / (2 * (Real.sqrt (m ^ 2 + r ^ 2)) ^ 3)

theorem dirac_cone_disk_flux (m R : ℝ) (hm : m ≠ 0) :
    (∫ r in (0 : ℝ)..R, diracConeRadialBerry m r) =
      m / (2 * |m|) - m / (2 * Real.sqrt (m ^ 2 + R ^ 2)) := by
  let F (r : ℝ) := -m / (2 * Real.sqrt (m ^ 2 + r ^ 2))
  have hx (r : ℝ) : 0 < m ^ 2 + r ^ 2 := by positivity
  have hd (r : ℝ) : HasDerivAt F (diracConeRadialBerry m r) r := by
    have hinner : HasDerivAt (fun x : ℝ => m ^ 2 + x ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).const_add (m ^ 2)
    have hsqrt := (Real.hasDerivAt_sqrt (hx r).ne').comp r hinner
    have hden : 2 * Real.sqrt (m ^ 2 + r ^ 2) ≠ 0 := by positivity
    apply ((hasDerivAt_const r (-m)).div (hsqrt.const_mul 2) hden).congr_deriv
    simp only [Function.comp_def, zero_mul, zero_sub, diracConeRadialBerry]
    field_simp [show Real.sqrt (m ^ 2 + r ^ 2) ≠ 0 by positivity] <;> ring
  have hc : Continuous (diracConeRadialBerry m) := by
    have hroot : Continuous (fun r : ℝ => Real.sqrt (m ^ 2 + r ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))
    exact (continuous_const.mul continuous_id).div (continuous_const.mul (hroot.pow 3))
      (fun r => by
        change 2 * Real.sqrt (m ^ 2 + r ^ 2) ^ 3 ≠ 0
        exact mul_ne_zero (by norm_num) (pow_ne_zero 3 (Real.sqrt_pos.2 (hx r)).ne'))
  have h := integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (hc.intervalIntegrable 0 R)
  calc
    _ = F R - F 0 := h
    _ = _ := by
      simp only [F, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_sq_eq_abs]
      ring

theorem dirac_cone_total_flux (m : ℝ) (hm : m ≠ 0) :
    Tendsto (fun R : ℝ => ∫ r in (0 : ℝ)..R, diracConeRadialBerry m r)
      atTop (𝓝 (m / (2 * |m|))) := by
  have hpow : Tendsto (fun R : ℝ => R ^ 2) atTop atTop :=
    tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)
  have hden : Tendsto (fun R : ℝ => 2 * Real.sqrt (m ^ 2 + R ^ 2)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _ hpow)).const_mul_atTop (by norm_num)
  have hzero : Tendsto (fun R : ℝ => m / (2 * Real.sqrt (m ^ 2 + R ^ 2))) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      ((tendsto_inv_atTop_zero.comp hden).const_mul m)
  have h := (tendsto_const_nhds (x := m / (2 * |m|))).sub hzero
  simpa only [sub_zero, ← dirac_cone_disk_flux m _ hm] using h

theorem dirac_cone_flux_sign (m R : ℝ) (hm : 0 < m) (hR : 0 ≤ R) :
    0 ≤ ∫ r in (0 : ℝ)..R, diracConeRadialBerry m r := by
  rw [dirac_cone_disk_flux m R hm.ne']
  have hroot : m ≤ Real.sqrt (m ^ 2 + R ^ 2) := by
    have hs : 0 ≤ Real.sqrt (m ^ 2 + R ^ 2) := Real.sqrt_nonneg _
    have hsq : m ^ 2 ≤ m ^ 2 + R ^ 2 := by nlinarith [sq_nonneg R]
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ m ^ 2 + R ^ 2)]
  have hden : 0 < 2 * m * Real.sqrt (m ^ 2 + R ^ 2) := by positivity
  apply sub_nonneg.mpr
  have hfrac : m / (2 * Real.sqrt (m ^ 2 + R ^ 2)) ≤ m / (2 * m) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [hroot]
  simpa [abs_of_pos hm] using hfrac

end Coelestis.CondensedMatter
