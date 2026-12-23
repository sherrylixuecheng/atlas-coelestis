import Mathlib

/-!
# Rescaling `[0, L]` to the unit interval

The substitution `x = L y` for `L > 0`: interval integrals over `[0, L]` become `L` times
integrals over `[0, 1]`, and `L²(0, L)` data rescale to `L²(0, 1)` data. Shared by the slab
diffusion and particle-in-a-box completeness proofs, which transfer unit-interval sine-series
results to a box of length `L`.
-/

set_option autoImplicit false

namespace CoelestisShared.IntervalRescale

open MeasureTheory Set

/-- Change of variables `x = L y` on `[0, L]`. -/
theorem integral_rescale {L : ℝ} (hL : 0 < L) (H : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..L, H x = L * ∫ y in (0 : ℝ)..1, H (L * y) := by
  rw [intervalIntegral.integral_comp_mul_left H hL.ne', mul_zero, mul_one, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]

/-- `L²(0, L)` data rescale to `L²(0, 1)` data. -/
theorem memLp_rescale {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) :
    MemLp (fun y => f (L * y)) 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
  have hpre : (fun y : ℝ => L * y) ⁻¹' Ioc 0 L = Ioc (0 : ℝ) 1 := by
    ext y
    simp only [mem_preimage, mem_Ioc]
    rw [mul_pos_iff_of_pos_left hL, mul_le_iff_le_one_right hL]
  have hmap : Measure.map (fun y : ℝ => L * y) (volume.restrict (Ioc (0 : ℝ) 1)) =
      ENNReal.ofReal |L⁻¹| • volume.restrict (Ioc 0 L) := by
    rw [← hpre, ← Measure.restrict_map (measurable_const_mul L) measurableSet_Ioc,
      Real.map_volume_mul_left hL.ne', Measure.restrict_smul]
  have h := hf.smul_measure (c := ENNReal.ofReal |L⁻¹|) ENNReal.ofReal_ne_top
  rw [← hmap] at h
  exact h.comp_of_map (measurable_const_mul L).aemeasurable

end CoelestisShared.IntervalRescale
