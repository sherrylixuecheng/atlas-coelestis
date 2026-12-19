import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Bethe's nonrelativistic Lamb-shift estimate (AM-17)

Bethe (Phys. Rev. 72, 339–341, 1947), equations (5), (6), (11), and (12).
Take the mass-subtracted dipole self-energy kernel as input. For a positive excitation
gap, integrate it up to a positive photon-energy cutoff and bound the error in dropping
the gap from the numerator of the logarithm. For a finite positive-gap channel model,
replace the leading logarithms by one weighted geometric mean and use the Coulomb
S-state sum rule as an explicit hypothesis. The final numerical check takes Bethe's
rounded hydrogen 2s inputs and neglects the 2p shift as in his estimate.

The positive-gap integral excludes negative-gap channels and their principal values.
The full hydrogen spectrum and sum rule, the effective excitation energy, and the
relativistic cutoff are physical inputs. Relativistic self-energy, recoil, and vacuum
polarization are outside this model.
-/

open scoped BigOperators Interval

set_option autoImplicit false

namespace Coelestis.AMOPhysics

/-- Integral of the positive-gap mass-subtracted kernel at a finite cutoff. -/
theorem bethe_cutoff_integral {gap cutoff : ℝ} (hGap : 0 < gap) (hCutoff : 0 ≤ cutoff) :
    (∫ k in (0 : ℝ)..cutoff, gap / (gap + k)) =
      gap * Real.log ((cutoff + gap) / gap) := by
  have hIntegrable := intervalIntegral.integral_comp_add_right
    (a := 0) (b := cutoff) (f := fun k : ℝ => k⁻¹) gap
  simp_rw [div_eq_mul_inv, add_comm gap]
  rw [intervalIntegral.integral_const_mul, hIntegrable, zero_add,
    integral_inv_of_pos hGap (by linarith), div_eq_mul_inv]

/-- Dropping the gap from the cutoff numerator gives a one-sided error of at most gap²/cutoff. -/
theorem bethe_cutoff_leading_log_error {gap cutoff : ℝ}
    (hGap : 0 < gap) (hCutoff : 0 < cutoff) :
    let error := (∫ k in (0 : ℝ)..cutoff, gap / (gap + k)) -
      gap * Real.log (cutoff / gap)
    0 ≤ error ∧ error ≤ gap ^ 2 / cutoff := by
  dsimp only
  rw [bethe_cutoff_integral hGap hCutoff.le]
  have hLog : Real.log ((cutoff + gap) / gap) =
      Real.log (cutoff / gap) + Real.log (1 + gap / cutoff) := by
    rw [← Real.log_mul (div_ne_zero hCutoff.ne' hGap.ne')
      (by positivity : (1 + gap / cutoff) ≠ 0)]
    congr 1
    field_simp
  rw [hLog, mul_add, add_sub_cancel_left]
  constructor
  · exact mul_nonneg hGap.le (Real.log_nonneg (by simp [div_nonneg hGap.le hCutoff.le]))
  · calc
      gap * Real.log (1 + gap / cutoff) ≤ gap * ((1 + gap / cutoff) - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hGap.le
      _ = gap ^ 2 / cutoff := by ring

/-- In a finite channel model the leading logs combine into one log of the effective gap.
The weights represent the excitation gaps times squared dipole velocity matrix elements
in units of c². The Coulomb S-state weighted sum is supplied as a hypothesis. -/
theorem bethe_s_state_leading_log {ι : Type*} [Fintype ι]
    (gap weight : ι → ℝ) (cutoff alpha Z rydberg n : ℝ)
    (hGap : ∀ i, 0 < gap i) (hCutoff : 0 < cutoff)
    (hWeight : 0 < ∑ i, weight i)
    (hSum : ∑ i, weight i = 4 * alpha ^ 2 * Z ^ 4 * rydberg / n ^ 3) :
    let effectiveGap := Real.exp ((∑ i, weight i * Real.log (gap i)) / (∑ i, weight i))
    2 * alpha / (3 * Real.pi) * (∑ i, weight i * Real.log (cutoff / gap i)) =
      (8 / (3 * Real.pi)) * alpha ^ 3 * Z ^ 4 * rydberg / n ^ 3 *
        Real.log (cutoff / effectiveGap) := by
  dsimp only
  let weightedLogs := ∑ i, weight i * Real.log (gap i)
  have hCollapse :
      (∑ i, weight i * Real.log (cutoff / gap i)) =
        (∑ i, weight i) * (Real.log cutoff - weightedLogs / (∑ i, weight i)) := by
    simp_rw [Real.log_div hCutoff.ne' (hGap _).ne', mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul]
    change (∑ i, weight i) * Real.log cutoff - weightedLogs = _
    rw [mul_div_cancel₀ _ hWeight.ne']
  rw [Real.log_div hCutoff.ne' (Real.exp_ne_zero _), Real.log_exp, hCollapse, hSum]
  ring

/-- The leading-log hydrogen estimate in MHz, using a cutoff of 511000 eV, an effective
excitation energy of 17.8 times 13.6 eV, and Bethe's rounded prefactor of 136 MHz. -/
theorem bethe_hydrogen_estimate_mhz :
    let estimate : ℝ := 136 * Real.log (511000 / (17.8 * 13.6))
    1035 < estimate ∧ estimate < 1050 := by
  dsimp only
  let ratio : ℝ := 511000 / (17.8 * 13.6)
  have hRatio : 0 < ratio := by norm_num [ratio]
  have hScale : 0 < (2 : ℝ) ^ 11 := by positivity
  have hLower : 11 * Real.log 2 < Real.log ratio := by
    have h := Real.log_lt_log hScale (show (2 : ℝ) ^ 11 < ratio by norm_num [ratio])
    simpa [Real.log_pow] using h
  have hUpper : Real.log ratio ≤ 11 * Real.log 2 + 0.031 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hRatio hScale)
    rw [Real.log_div hRatio.ne' hScale.ne', Real.log_pow] at h
    have hSmall : ratio / (2 : ℝ) ^ 11 - 1 < 0.031 := by norm_num [ratio]
    norm_num at h
    linarith
  change 1035 < 136 * Real.log ratio ∧ 136 * Real.log ratio < 1050
  constructor
  · linarith [Real.log_two_gt_d9]
  · have hTwo : Real.log 2 < (347 / 500 : ℝ) :=
      Real.log_two_lt_d9.trans (by norm_num)
    calc
      136 * Real.log ratio ≤ 136 * (11 * Real.log 2 + 0.031) :=
        mul_le_mul_of_nonneg_left hUpper (by norm_num)
      _ < 136 * (11 * (347 / 500 : ℝ) + 0.031) := by gcongr
      _ < 1050 := by norm_num

end Coelestis.AMOPhysics
