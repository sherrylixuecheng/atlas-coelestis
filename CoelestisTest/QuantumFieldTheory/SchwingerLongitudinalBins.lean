import Coelestis.QuantumFieldTheory.SchwingerLongitudinalBins

/-! Tests for `SchwingerLongitudinalBins` (QF-25).

Known answers: with `b = 2π` and `L = 1` the momentum spacing equals the window growth rate, so
the window at `t = 3` holds `3` modes and at `t = 5/2` holds `⌊5/2⌋ = 2` modes.
Witnesses: at `b = 2π`, `L = 1`, `t = 5/2` the membership criterion admits `k = 2` and rejects
`k = 3`; the count error `|2/(5/2) - 1| = 1/5` is within `1/t = 2/5`; and the scaled count
converges to the density `1`. -/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

example : (schwingerLongitudinalBins (2 * Real.pi) 1 3).card = 3 := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  norm_num [schwingerLongitudinalBins, div_self hπ]

private lemma two_pi_pos : 0 < 2 * Real.pi := by positivity

/-- Known answer: the window at `t = 5/2` holds two modes. -/
private lemma card_five_halves : (schwingerLongitudinalBins (2 * Real.pi) 1 (5 / 2)).card = 2 := by
  have hfloor : ⌊(5 / 2 : ℝ)⌋₊ = 2 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  simp [schwingerLongitudinalBins, hfloor]

/-- Witness of the membership criterion: `k = 2` lies in the window. -/
example : 2 ∈ schwingerLongitudinalBins (2 * Real.pi) 1 (5 / 2) :=
  (schwinger_longitudinal_mem (2 * Real.pi) 1 (5 / 2) two_pi_pos one_pos (by norm_num) 2).2
    ⟨by norm_num, by nlinarith [Real.pi_pos]⟩

/-- Witness of the membership criterion: `k = 3` lies beyond the window. -/
example : 3 ∉ schwingerLongitudinalBins (2 * Real.pi) 1 (5 / 2) := by
  rw [schwinger_longitudinal_mem (2 * Real.pi) 1 (5 / 2) two_pi_pos one_pos (by norm_num) 3]
  rintro ⟨-, h⟩
  nlinarith [Real.pi_pos]

/-- Witness of the count error at a non-integer time, combined with the known count. -/
example : |(2 : ℝ) / (5 / 2) - 2 * Real.pi * 1 / (2 * Real.pi)| ≤ (5 / 2 : ℝ)⁻¹ := by
  have h := schwinger_longitudinal_count_error (2 * Real.pi) 1 (5 / 2) two_pi_pos one_pos
    (by norm_num)
  rwa [card_five_halves, Nat.cast_ofNat] at h

/-- Witness of the density limit for unit spacing. -/
example : Tendsto (fun t : ℝ => ((schwingerLongitudinalBins (2 * Real.pi) 1 t).card : ℝ) / t)
    atTop (𝓝 1) := by
  have h := schwinger_longitudinal_count_limit (2 * Real.pi) 1 two_pi_pos one_pos
  rwa [mul_one, div_self two_pi_pos.ne'] at h

end Coelestis.QuantumFieldTheory
