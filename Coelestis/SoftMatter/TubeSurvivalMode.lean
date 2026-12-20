import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# PS-11 · Survival in the symmetric absorbing tube walk

There are (m) lattice spacings between absorbing ends. The finite-step
survival probability is computed by backward conditioning: every
interior site averages its two neighbors, and absorbing ends give zero.
The first Dirichlet sine mode is multiplied at every step by
`cos (π / m)`. Comparison with this positive mode gives two-sided
survival bounds with the same geometric factor. For a segment with
`2 * N` spacings, its first-mode gap gives a limiting cubic inverse
rate when the mean holding time is proportional to `N`. The model
does not identify the microscopic renewal displacement.

Catalogue ID: PS-11. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.SoftMatter

/-- Survival through the step horizon for an unbiased walk killed at the tube ends. -/
noncomputable def tubeSurvival (m : ℕ) : ℕ → ℕ → ℝ
  | 0, i => if 0 < i ∧ i < m then 1 else 0
  | n + 1, i => if 0 < i ∧ i < m then
      (tubeSurvival m n (i - 1) + tubeSurvival m n (i + 1)) / 2 else 0

theorem tube_survival_first_mode_bounds (m : ℕ) (hm : 2 ≤ m) (n i : ℕ) (hi : i ≤ m) :
    let a := Real.pi / (m : ℝ)
    let mode := Real.cos a ^ n * Real.sin ((i : ℝ) * a)
    mode ≤ tubeSurvival m n i ∧ Real.sin a * tubeSurvival m n i ≤ mode := by
  let a := Real.pi / (m : ℝ)
  let mode (k j : ℕ) := Real.cos a ^ k * Real.sin ((j : ℝ) * a)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmP : 0 < (m : ℝ) := by linarith
  have ha : 0 < a := div_pos Real.pi_pos hmP
  have haM : (m : ℝ) * a = Real.pi := by
    dsimp [a]
    field_simp
  have haHalf : a ≤ Real.pi / 2 := by nlinarith
  have hEnd (k : ℕ) : mode k 0 = 0 ∧ mode k m = 0 := by simp [mode, haM]
  have hStep (k j : ℕ) (hj : 0 < j) :
      (mode k (j - 1) + mode k (j + 1)) / 2 = mode (k + 1) j := by
    have hsub : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
    have hmSub : ((j : ℝ) - 1) * a = (j : ℝ) * a - a := by ring
    have hmAdd : ((j : ℝ) + 1) * a = (j : ℝ) * a + a := by ring
    simp only [mode, hsub, Nat.cast_add, Nat.cast_one, hmSub, hmAdd,
      Real.sin_sub, Real.sin_add, pow_succ]
    ring
  have hSin (j : ℕ) (hj : 0 < j ∧ j < m) : Real.sin a ≤ Real.sin ((j : ℝ) * a) := by
    have hjL : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
    have hjU : (j : ℝ) + 1 ≤ m := by
      exact_mod_cast (by omega : j + 1 ≤ m)
    have hleft : a ≤ (j : ℝ) * a := by nlinarith
    have hright : a ≤ Real.pi - (j : ℝ) * a := by nlinarith
    by_cases hMid : (j : ℝ) * a ≤ Real.pi / 2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hMid hleft
    · rw [← Real.sin_pi_sub ((j : ℝ) * a)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith) hright
  change mode n i ≤ tubeSurvival m n i ∧ Real.sin a * tubeSurvival m n i ≤ mode n i
  induction n generalizing i with
  | zero =>
    by_cases hInterior : 0 < i ∧ i < m
    · simpa [tubeSurvival, hInterior, mode] using
        ⟨Real.sin_le_one ((i : ℝ) * a), hSin i hInterior⟩
    · have hEndIndex : i = 0 ∨ i = m := by omega
      rcases hEndIndex with rfl | rfl
      · simp [tubeSurvival, (hEnd 0).1]
      · simp [tubeSurvival, (hEnd 0).2]
  | succ n ih =>
    by_cases hInterior : 0 < i ∧ i < m
    · obtain ⟨hl, hul⟩ := ih (i - 1) (by omega)
      obtain ⟨hr, hur⟩ := ih (i + 1) (by omega)
      simp only [tubeSurvival, ite_eq_left hInterior, ← hStep n i hInterior.1]
      constructor
      · linarith
      · linarith only [hul, hur]
    · have hEndIndex : i = 0 ∨ i = m := by omega
      rcases hEndIndex with rfl | rfl
      · simp [tubeSurvival, (hEnd (n + 1)).1]
      · simp [tubeSurvival, (hEnd (n + 1)).2]

/-- Cubic inverse first-mode rate for a holding-time scale `c * N`. -/
theorem tube_inverse_mode_rate_cubic (c : ℝ) :
    Tendsto (fun N : ℕ => (c * (N : ℝ) / (1 - Real.cos (Real.pi / (2 * (N : ℝ))))) /
      (N : ℝ) ^ 3) atTop (𝓝 (8 * c / Real.pi ^ 2)) := by
  let x (N : ℕ) := Real.pi / (4 * (N : ℝ))
  have hN : ∀ᶠ N : ℕ in atTop, N ≠ 0 := (eventually_gt_atTop 0).mono (fun _ h => Nat.ne_of_gt h)
  have hx : Tendsto x atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_const_nhds.div_atTop ?_, ?_⟩
    · exact (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num)
    · filter_upwards [hN] with N hNe
      change x N ≠ 0
      have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hNe
      exact div_ne_zero Real.pi_ne_zero (mul_ne_zero (by norm_num) hNR)
  have hSinc := Real.tendsto_sin_div_nhdsNE_zero.comp hx
  have hGap : Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * (1 - Real.cos (Real.pi / (2 * (N : ℝ)))))
      atTop (𝓝 (Real.pi ^ 2 / 8)) := by
    have hlim := (hSinc.pow 2).const_mul (Real.pi ^ 2 / 8)
    rw [one_pow, mul_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [hN] with N hNe
    have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hNe
    have hdouble : Real.pi / (2 * (N : ℝ)) = 2 * x N := by
      dsimp [x]
      field_simp
      ring
    have hSincN : x N ≠ 0 := div_ne_zero Real.pi_ne_zero (mul_ne_zero (by norm_num) hNR)
    rw [hdouble, Real.cos_two_mul_eq_one_sub]
    have hX : (N : ℝ) * x N = Real.pi / 4 := by
      dsimp [x]
      field_simp
    change Real.pi ^ 2 / 8 * (Real.sin (x N) / x N) ^ 2 =
      (N : ℝ) ^ 2 * (1 - (1 - 2 * Real.sin (x N) ^ 2))
    rw [show Real.pi ^ 2 / 8 = 2 * ((N : ℝ) * x N) ^ 2 by rw [hX]; ring]
    field_simp
    ring
  have hlim := (tendsto_const_nhds (x := c)).div hGap (by positivity : Real.pi ^ 2 / 8 ≠ 0)
  rw [div_div_eq_mul_div, mul_comm c] at hlim
  refine hlim.congr' ?_
  filter_upwards [hN] with N hNe
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hNe
  let gap := 1 - Real.cos (Real.pi / (2 * (N : ℝ)))
  change c / ((N : ℝ) ^ 2 * gap) = (c * (N : ℝ) / gap) / (N : ℝ) ^ 3
  by_cases hGapN : gap = 0
  · simp [hGapN]
  · field_simp

end Coelestis.SoftMatter
