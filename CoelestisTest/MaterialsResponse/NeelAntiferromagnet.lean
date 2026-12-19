import Coelestis.MaterialsResponse.NeelAntiferromagnet

/-!
# Tests for MR-31 · Néel two-sublattice mean-field antiferromagnet

1. **The hypotheses can hold together** (the statements are not vacuous): with
   `n = μ = k_B = 1` and `γ = 4`, `C = 1` and `T_N = γ C / 2 = 2`. At `T = 3 > T_N` paramagnetic
   curves exist, so `neel_curieWeiss_susceptibility` applies to real functions; at `T = 1 < T_N`
   a staggered solution and canted perpendicular solutions exist.
2. **Known answers**: `T_N = 2` for the values above; the Curie–Weiss susceptibility at `T = 3` is
   `C / (T + T_N) = 1/5`; it equals `χ_⊥ = 1 / γ` at `T = T_N` (`C / (2 T_N) = 1/4`); `M_A = M_B = 0`
   solves the zero-field equations; the planar response to the zero field is `0`.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse.Test

open Coelestis.MaterialsResponse

/-- Known answer: `T_N = γ C / 2 = 4 · 1 / 2 = 2`. -/
example : neelTemperature 1 1 1 4 = 2 := by norm_num [neelTemperature, curieConstant]

/-- Known answer: at `T = T_N` the Curie–Weiss value `C / (T + T_N)` equals `1 / γ`. -/
example : curieConstant 1 1 1 / (neelTemperature 1 1 1 4 + neelTemperature 1 1 1 4) = 1 / 4 := by
  norm_num [neelTemperature, curieConstant]

/-- Known answer: the general identity `C / (2 T_N) = 1 / γ`. -/
example (n μ kB γ : ℝ) (hn : 0 < n) (hμ : 0 < μ) (hkB : 0 < kB) (hγ : 0 < γ) :
    curieConstant n μ kB / (neelTemperature n μ kB γ + neelTemperature n μ kB γ) = 1 / γ := by
  unfold neelTemperature curieConstant
  field_simp <;> ring

/-- Known answer: `M_A = M_B = 0` solves the zero-field Néel equations. -/
example (n μ kB γ T : ℝ) : NeelSelfConsistent n μ kB γ T 0 0 0 := by
  simp [NeelSelfConsistent, Real.tanh_zero]

/-- Known answer: the planar sublattice response to zero field is zero. -/
example (n μ kB T : ℝ) : sublatticeResponse n μ kB T 0 0 = (0, 0) := by
  simp [sublatticeResponse]

/-- Test 1a: above `T_N` (`T = 3`) magnetization curves exist, and the susceptibility is
`C / (T + T_N) = 1 / 5`. -/
example : ∃ M : ℝ → ℝ, M 0 + M 0 = 0 ∧ HasDerivAt (fun H => M H + M H) (1 / 5) 0 := by
  obtain ⟨M, hM⟩ := neel_exists_uniform_curve (n := 1) (μ := 1) (kB := 1) (γ := 4) (T := 3)
    one_pos one_pos one_pos (by norm_num) (by norm_num)
  have h := neel_curieWeiss_susceptibility one_pos one_pos one_pos (by norm_num) (by norm_num)
    (by norm_num [neelTemperature, curieConstant]) hM
  refine ⟨M, h.2.1, ?_⟩
  convert h.2.2 using 1
  norm_num [neelTemperature, curieConstant]

/-- Test 1b: below `T_N = 2` (at `T = 1`) a staggered zero-field solution exists. -/
example : ∃ m, m ≠ 0 ∧ NeelSelfConsistent 1 1 1 4 1 0 m (-m) :=
  (neel_staggered_iff one_pos one_pos one_pos one_pos).2
    (by norm_num [neelTemperature, curieConstant])

/-- Test 1c: below `T_N` canted solutions exist in a small perpendicular field. -/
example : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ H : ℝ, |H| < 2 * 4 * m₀ →
    ∃ s : ℝ, s ≠ 0 ∧ NeelPlanarSelfConsistent 1 1 1 4 1 0 H s (H / (2 * 4)) (-s) (H / (2 * 4)) := by
  obtain ⟨m₀, hm₀, -, h⟩ := neel_perp_exists (n := 1) (μ := 1) (kB := 1) (γ := 4) (T := 1)
    one_pos one_pos one_pos (by norm_num) one_pos (by norm_num [neelTemperature, curieConstant])
  refine ⟨m₀, hm₀, fun H hH => ?_⟩
  obtain ⟨s, hs, -, hsol⟩ := h H hH
  exact ⟨s, hs, hsol⟩

/-- Known answer: above `T_N` no staggered order (`T = 3`, `T_N = 2`). -/
example : ¬ ∃ m, m ≠ 0 ∧ NeelSelfConsistent 1 1 1 4 3 0 m (-m) := by
  rw [neel_staggered_iff one_pos one_pos one_pos (by norm_num)]
  norm_num [neelTemperature, curieConstant]

end Coelestis.MaterialsResponse.Test
