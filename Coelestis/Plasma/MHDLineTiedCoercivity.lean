import Mathlib

/-!
# PL-10 · A coercive bound for scalar line-tied magnetic tension

A displacement pinned at the left endpoint satisfies a Poincaré bound
on [0,L]. Completing a square after using u(x) = ∫₀ˣ u' controls its
mass norm by L² times the derivative energy. A strictly positive lower
bound for variable tension then gives a quantitative restoring energy.
This is the one-dimensional tension sector, with no pressure or
current-driven terms.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Set MeasureTheory
/-- Pinning removes the zero mode and gives a quantitative tension bound. -/
theorem mhd_line_tied_coercivity (L T₀ : ℝ) (hL : 0 < L) (hT₀ : 0 < T₀)
    (u du T : ℝ → ℝ) (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : Continuous du) (hT : Continuous T) (h0 : u 0 = 0)
    (hTmin : ∀ x ∈ Icc 0 L, T₀ ≤ T x) :
    T₀ * (∫ x in (0 : ℝ)..L, u x ^ 2) ≤ L ^ 2 * ∫ x in (0 : ℝ)..L, T x * du x ^ 2 := by
  have hU : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have hD2 : Continuous (fun x => du x ^ 2) := hdu.pow 2
  let E := ∫ y in (0 : ℝ)..L, du y ^ 2
  have hE : 0 ≤ E := intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
  have hPoint (x : ℝ) (hx : x ∈ Icc 0 L) : u x ^ 2 ≤ L * E := by
    have hESmall : (∫ y in (0 : ℝ)..x, du y ^ 2) ≤ E :=
      intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
        (Filter.Eventually.of_forall fun y => sq_nonneg (du y)) (hD2.intervalIntegrable _ _)
    have hFTC : (∫ y in (0 : ℝ)..x, du y) = u x := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hu y)
        (hdu.intervalIntegrable _ _), h0, sub_zero]
    have hSquare : 0 ≤ ∫ y in (0 : ℝ)..x, (x * du y - u x) ^ 2 :=
      intervalIntegral.integral_nonneg hx.1 (fun y _ => sq_nonneg _)
    have hExpand : (fun y : ℝ => (x * du y - u x) ^ 2) =
        fun y => (x ^ 2 * du y ^ 2 - (2 * x * u x) * du y) + u x ^ 2 := by
      funext y
      ring
    have hi2 := ((hD2.const_mul (x ^ 2)).intervalIntegrable (μ := volume) 0 x)
    have hi1 := ((hdu.const_mul (2 * x * u x)).intervalIntegrable (μ := volume) 0 x)
    rw [hExpand, intervalIntegral.integral_add (hi2.sub hi1) (by simp),
      intervalIntegral.integral_sub hi2 hi1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hFTC, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul] at hSquare
    rcases hx.1.eq_or_lt with hz | hz
    · simp [← hz, h0, mul_nonneg hL.le hE]
    · have hLocal : u x ^ 2 ≤ x * ∫ y in (0 : ℝ)..x, du y ^ 2 := by
        apply le_of_mul_le_mul_left _ hz
        nlinarith only [hSquare]
      exact hLocal.trans ((mul_le_mul_of_nonneg_left hESmall hx.1).trans
        (mul_le_mul_of_nonneg_right hx.2 hE))
  have hControl := intervalIntegral.integral_mono_on hL.le
    ((hU.pow 2).intervalIntegrable (μ := volume) 0 L) (by simp) hPoint
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hControl
  have hWeighted := intervalIntegral.integral_mono_on (μ := volume) hL.le
    ((hD2.const_mul T₀).intervalIntegrable 0 L)
    ((hT.mul hD2).intervalIntegrable 0 L)
    (fun x hx => mul_le_mul_of_nonneg_right (hTmin x hx) (sq_nonneg (du x)))
  rw [intervalIntegral.integral_const_mul] at hWeighted
  change T₀ * E ≤ _ at hWeighted
  calc
    _ ≤ T₀ * (L * (L * E)) := mul_le_mul_of_nonneg_left hControl hT₀.le
    _ = L ^ 2 * (T₀ * E) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hWeighted (sq_nonneg L)

end Coelestis.Plasma
