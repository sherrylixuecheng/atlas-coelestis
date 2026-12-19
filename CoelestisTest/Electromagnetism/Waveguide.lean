import Coelestis.Electromagnetism.Waveguide

/-!
# Tests for EL-25 · Modes and cutoff frequencies of a hollow rectangular waveguide

1. **The hypotheses can hold together** (the statements are not vacuous): the TE₁₀ mode of a
   `2 × 1` guide at `ω = π`, `c = 1` (above its cutoff `π/2`) has a real nonzero `k_z` with
   `k_z² = 3π²/4`, and the guided field then solves the wave equation; the TM₁₁ mode is nontrivial;
   the zero transverse field satisfies every hypothesis of `no_TEM_mode`.
2. **Known answers**:
   - the TE₀₀ scalar profile is constant but is not a physical Maxwell TE mode;
   - `k_c²(TE₁₀) = π²/4` and its angular cutoff frequency `c π / 2` for `a = 2`;
   - `TM_m0` vanishes identically (no TM mode with a zero index);
   - `TM₁₁` equals `1` at the centre of the guide;
   - in the `2 × 1` guide `k_c²(TM₁₁) = 5π²/4 > π²/4`, and `TE₀₁` (`k_c² = π²`) lies above `TE₁₀`;
   - below cutoff (`ω = π/4` in the `2 × 1` guide, `c = 1`) no real nonzero `k_z` exists.
-/

namespace Coelestis.Electromagnetism.Test

open Coelestis.Electromagnetism Real

/-- Test 2a: `k_c² = π²/4` for TE₁₀ in a guide of width `2`. -/
example (b : ℝ) : cutoffWavenumberSq 2 b 1 0 = π ^ 2 / 4 := by
  simp [cutoffWavenumberSq]; ring

/-- The TE₀₀ scalar Neumann profile is constant; it is not a physical Maxwell mode. -/
example (a b x y : ℝ) : teMode a b 0 0 x y = 1 := by simp [teMode]

/-- Test 2a': the TE₁₀ cutoff frequency for `a = 2` is `cπ/2`. -/
example (b c : ℝ) (hb : 0 < b) (hc : 0 < c) :
    c * √(cutoffWavenumberSq 2 b 1 0) = c * π / 2 :=
  te10_cutoffFrequency (by norm_num) hb hc

/-- Test 1a: TE₁₀ of the `2 × 1` guide propagates at `ω = π`, `c = 1`. -/
example : ∃ kz : ℝ, kz ≠ 0 ∧ kz ^ 2 = π ^ 2 / 1 ^ 2 - cutoffWavenumberSq 2 1 1 0 := by
  have hK : 0 ≤ cutoffWavenumberSq 2 1 1 0 := by unfold cutoffWavenumberSq; positivity
  refine (propagates_iff one_pos pi_pos.le hK).mpr ?_
  rw [one_mul, show cutoffWavenumberSq 2 1 1 0 = (π / 2) ^ 2 by simp [cutoffWavenumberSq],
    sqrt_sq (by positivity)]
  linarith [pi_pos]

/-- Test 1b: with `k_z = √3 π/2` the guided TE₁₀ field solves the wave equation (`c = 1`, `ω = π`). -/
example : ∀ x y z t, waveResidual 1 (guidedField (teMode 2 1 1 0) (√3 * π / 2 : ℝ) π) x y z t = 0 := by
  refine (te_waveEquation_iff (c := 1) (a := 2) (b := 1) (by norm_num) (by norm_num)
    (by norm_num) 1 0 (by norm_num) _ π).mpr ?_
  have h3 : (√3 : ℝ) ^ 2 = 3 := sq_sqrt (by norm_num)
  have hr : (√3 * π / 2) ^ 2 = π ^ 2 / 1 ^ 2 - cutoffWavenumberSq 2 1 1 0 := by
    simp only [cutoffWavenumberSq]
    rw [div_pow, mul_pow, h3]; push_cast; ring
  rw [← Complex.ofReal_pow, hr]; push_cast; ring

/-- Test 1c: TM₁₁ is a nontrivial mode. -/
example : ∃ x y, tmMode 2 1 1 1 x y ≠ 0 :=
  (tmMode_ne_zero_iff (by norm_num) (by norm_num) 1 1).mpr ⟨one_ne_zero, one_ne_zero⟩

/-- Test 2b: TM modes with a zero index vanish identically. -/
example (a b x y : ℝ) (n : ℕ) : tmMode a b 0 n x y = 0 := by simp [tmMode]

/-- Test 2c: TM₁₁ equals `1` at the centre `(a/2, b/2)` of the `2 × 1` guide. -/
example : tmMode 2 1 1 1 1 (1 / 2) = 1 := by
  simp only [tmMode]
  rw [show (1 : ℕ) * π / 2 * 1 = π / 2 by push_cast; ring,
    show (1 : ℕ) * π / 1 * (1 / 2) = π / 2 by push_cast; ring, sin_pi_div_two]
  norm_num

/-- Test 2d: in the `2 × 1` guide TM₁₁ (`5π²/4`) and TE₀₁ (`π²`) lie above TE₁₀ (`π²/4`). -/
example : cutoffWavenumberSq 2 1 1 1 = 5 * π ^ 2 / 4 ∧ cutoffWavenumberSq 2 1 0 1 = π ^ 2 ∧
    cutoffWavenumberSq 2 1 1 0 < cutoffWavenumberSq 2 1 1 1 ∧
    cutoffWavenumberSq 2 1 1 0 ≤ cutoffWavenumberSq 2 1 0 1 := by
  refine ⟨by simp [cutoffWavenumberSq]; ring, by simp [cutoffWavenumberSq], ?_, ?_⟩
  · exact (te10_dominant (by norm_num) (by norm_num)).2.1 1 1 one_ne_zero one_ne_zero
  · exact (te10_dominant (by norm_num) (by norm_num)).1 0 1 (by simp)

/-- Test 2e: below cutoff (`ω = π/4 < π/2`) there is no real propagating `k_z`. -/
example : ¬ ∃ kz : ℝ, kz ≠ 0 ∧ kz ^ 2 = (π / 4) ^ 2 / 1 ^ 2 - cutoffWavenumberSq 2 1 1 0 := by
  have hK : 0 ≤ cutoffWavenumberSq 2 1 1 0 := by unfold cutoffWavenumberSq; positivity
  rw [propagates_iff one_pos (by positivity) hK, one_mul,
    show cutoffWavenumberSq 2 1 1 0 = (π / 2) ^ 2 by simp [cutoffWavenumberSq],
    sqrt_sq (by positivity), not_lt]
  linarith [pi_pos]

/-- Test 1d: the zero transverse field satisfies every hypothesis of `no_TEM_mode`. -/
example : ∀ x ∈ Set.Icc (0 : ℝ) 2, ∀ y ∈ Set.Icc (0 : ℝ) 1,
    (fun _ _ => (0 : ℝ)) x y = 0 ∧ (fun _ _ => (0 : ℝ)) x y = 0 :=
  no_TEM_mode (Ex := fun _ _ => 0) (Ey := fun _ _ => 0) (by norm_num) (by norm_num)
    contDiff_const contDiff_const (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp)
    (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩)

end Coelestis.Electromagnetism.Test
