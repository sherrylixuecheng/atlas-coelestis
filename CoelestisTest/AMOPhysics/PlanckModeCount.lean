import Coelestis.AMOPhysics.PlanckModeCount

/-! AM-16 · Tests for `octantLatticeCount`, `cubeModeCount` and the mode-density limits.

Known answers: no positive integer triple has `n₁² + n₂² + n₃² ≤ 1`, the only one with
`n₁² + n₂² + n₃² ≤ 4` is `(1, 1, 1)`, so a unit cube with `c = 1` has exactly two modes (two
polarizations of the lowest mode, frequency `√3 / 2`) at frequency at most `1`. Witness: `c = 1`
and `ν = 1` satisfy the hypotheses of the limit theorems, giving `8 π / 3` modes per unit volume
below unit frequency. -/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open Filter Topology Real

example : octantLatticeCount 1 = 0 := by
  unfold octantLatticeCount
  rw [Nat.card_eq_zero]
  left
  refine ⟨fun ⟨n, hpos, hle⟩ => ?_⟩
  rw [Fin.sum_univ_three] at hle
  have h0 : (1 : ℝ) ≤ ((n 0 : ℕ) : ℝ) := by exact_mod_cast hpos 0
  have h1 : (1 : ℝ) ≤ ((n 1 : ℕ) : ℝ) := by exact_mod_cast hpos 1
  have h2 : (1 : ℝ) ≤ ((n 2 : ℕ) : ℝ) := by exact_mod_cast hpos 2
  nlinarith

example : octantLatticeCount 2 = 1 := by
  unfold octantLatticeCount
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨fun _ => 1, fun _ => one_pos, by norm_num [Fin.sum_univ_three]⟩, ?_⟩
  rintro ⟨n, hpos, hle⟩
  rw [Fin.sum_univ_three] at hle
  have hN : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 ≤ 4 := by
    have : ((n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 : ℕ) : ℝ) ≤ ((4 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  have e0 : n 0 ≤ 1 := by nlinarith
  have e1 : n 1 ≤ 1 := by nlinarith
  have e2 : n 2 ≤ 1 := by nlinarith
  apply Subtype.ext
  funext i
  fin_cases i <;> simp <;> omega

example : cubeModeCount 1 1 1 = 2 := by
  have hcount : octantLatticeCount 2 = 1 := by
    unfold octantLatticeCount
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨fun _ => 1, fun _ => one_pos, by norm_num [Fin.sum_univ_three]⟩, ?_⟩
    rintro ⟨n, hpos, hle⟩
    rw [Fin.sum_univ_three] at hle
    have hN : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 ≤ 4 := by
      have : ((n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 : ℕ) : ℝ) ≤ ((4 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have h0 := hpos 0
    have h1 := hpos 1
    have h2 := hpos 2
    have e0 : n 0 ≤ 1 := by nlinarith
    have e1 : n 1 ≤ 1 := by nlinarith
    have e2 : n 2 ≤ 1 := by nlinarith
    apply Subtype.ext
    funext i
    fin_cases i <;> simp <;> omega
  unfold cubeModeCount
  conv_rhs => rw [show (2 : ℕ) = 2 * octantLatticeCount 2 by rw [hcount]]
  unfold octantLatticeCount
  congr 1
  refine Nat.card_congr (Equiv.subtypeEquivRight fun n => and_congr_right' ?_)
  rw [← Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)]
  constructor <;> intro h <;> norm_num at h ⊢ <;> linarith

/-- Witness: unit speed of light and unit frequency give `8 π / 3` modes per unit volume. -/
example : Tendsto (fun L : ℝ => (cubeModeCount 1 L 1 : ℝ) / L ^ 3) atTop (𝓝 (8 * π / 3)) := by
  have h := cubeModeCount_div_volume_tendsto 1 1 one_pos zero_le_one
  norm_num at h
  exact h

/-- Witness for the band form: from `0` to `1` the density integrates to `8 π / 3`. -/
example : Tendsto (fun L : ℝ => ((cubeModeCount 1 L 1 : ℝ) - cubeModeCount 1 L 0) / L ^ 3) atTop
    (𝓝 (8 * π / 3)) := by
  have h := cubeModeCount_band_div_volume_tendsto 1 0 1 one_pos le_rfl zero_le_one
  have hint : (∫ ν in (0 : ℝ)..1, 8 * π * ν ^ 2 / (1 : ℝ) ^ 3) = 8 * π / 3 := by
    have hfun : (fun ν : ℝ => 8 * π * ν ^ 2 / (1 : ℝ) ^ 3) = fun ν => (8 * π) * ν ^ 2 := by
      funext ν; ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  rwa [hint] at h

end Coelestis.AMOPhysics
