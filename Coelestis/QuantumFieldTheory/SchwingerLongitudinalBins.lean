import Mathlib

/-!
# QF-25 · Longitudinal mode counting in a finite periodic box

In length L, positive longitudinal momenta are spaced by 2π/L. The
constant-field crossing window of width b t therefore contains
floor(bLt/(2π)) positive modes. The scaled count has a uniform O(1/t)
error and converges to the longitudinal density. For independent modes
with a fixed transverse occupation, the log-persistence limit follows.
The Dirac-mode occupation and the simultaneous transverse-box limit
remain separate.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- Positive longitudinal momentum indices in the crossing window. -/
noncomputable def schwingerLongitudinalBins (b L t : ℝ) : Finset ℕ :=
  Finset.Ioc 0 ⌊b * L / (2 * Real.pi) * t⌋₊

/-- A positive index is included exactly when its allowed momentum is
below the end of the crossing window. -/
theorem schwinger_longitudinal_mem (b L t : ℝ) (hb : 0 < b) (hL : 0 < L) (ht : 0 ≤ t)
    (k : ℕ) :
    k ∈ schwingerLongitudinalBins b L t ↔ 0 < k ∧ 2 * Real.pi * (k : ℝ) / L ≤ b * t := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have hA : 0 ≤ b * L / (2 * Real.pi) * t := by positivity
  simp only [schwingerLongitudinalBins, Finset.mem_Ioc, Nat.le_floor_iff hA]
  constructor
  · rintro ⟨hk, hTop⟩
    refine ⟨hk, (div_le_iff₀ hL).mpr ?_⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ hπ] at hTop
    convert hTop using 1 <;> ring
  · rintro ⟨hk, hTop⟩
    refine ⟨hk, ?_⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ hπ]
    have h := (div_le_iff₀ hL).mp hTop
    convert h using 1 <;> ring

/-- The normalized finite-box count is within one mode per time of its limit. -/
theorem schwinger_longitudinal_count_error (b L t : ℝ)
    (hb : 0 < b) (hL : 0 < L) (ht : 0 < t) :
    |((schwingerLongitudinalBins b L t).card : ℝ) / t - b * L / (2 * Real.pi)| ≤ t⁻¹ := by
  let c := b * L / (2 * Real.pi)
  have ha : 0 ≤ c * t := by positivity
  have hUpper : (⌊c * t⌋₊ : ℝ) ≤ c * t := Nat.floor_le ha
  have hLower : c * t < (⌊c * t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  change |((Finset.Ioc 0 ⌊c * t⌋₊).card : ℝ) / t - c| ≤ _
  rw [Nat.card_Ioc, Nat.sub_zero]
  have hh : (⌊c * t⌋₊ : ℝ) / t ≤ c := (div_le_iff₀ ht).mpr hUpper
  rw [abs_of_nonpos (sub_nonpos.mpr hh), inv_eq_one_div, neg_sub, sub_le_iff_le_add, ← add_div]
  apply (le_div_iff₀ ht).mpr
  linarith

/-- The longitudinal box density per unit time. -/
theorem schwinger_longitudinal_count_limit (b L : ℝ) (hb : 0 < b) (hL : 0 < L) :
    Tendsto (fun t : ℝ => ((schwingerLongitudinalBins b L t).card : ℝ) / t)
      atTop (𝓝 (b * L / (2 * Real.pi))) := by
  let c := b * L / (2 * Real.pi)
  have hZero : Tendsto (fun t : ℝ => ((schwingerLongitudinalBins b L t).card : ℝ) / t - c)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simpa [Real.norm_eq_abs, c] using schwinger_longitudinal_count_error b L t hb hL ht
  simpa [c] using hZero.add_const c

/-- Independent pairs in one transverse channel have the predicted
longitudinal contribution to the normalized log vacuum-decay density. -/
theorem schwinger_longitudinal_log_rate (b L p : ℝ) (hb : 0 < b) (hL : 0 < L) :
    Tendsto (fun t : ℝ => -Real.log ((1 - p) ^ (schwingerLongitudinalBins b L t).card) / t)
      atTop (𝓝 ((b * L / (2 * Real.pi)) * (-Real.log (1 - p)))) := by
  refine ((schwinger_longitudinal_count_limit b L hb hL).mul_const
    (-Real.log (1 - p))).congr fun t => ?_
  rw [Real.log_pow]
  ring

theorem schwinger_longitudinal_bins_zero (b L : ℝ) (hb : 0 < b) (hL : 0 < L) :
    schwingerLongitudinalBins b L 0 = ∅ := by
  simp [schwingerLongitudinalBins, hb, hL]

end Coelestis.QuantumFieldTheory
