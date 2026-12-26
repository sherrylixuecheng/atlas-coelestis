import Coelestis.CriticalPhenomena.YangLeeZerosMomentFree
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# The inverse-root moment hypothesis in the Yang-Lee disk theorem (CP-37)

Theory: a zero-free disk gives an analytic limiting pressure when the normalized inverse-root
moments converge (CP-37.9).
Setting: one root per volume with unit weight; the root alternates between `2i` and `-2i`.
Proved: degree bound, zero exclusion and convergence of the real pressure on the whole real
segment all hold, while the finite-volume pressure has no limit at the point `i/2` of the disk.
Proof sketch: complex conjugate roots give the same modulus at real points; at `i/2` the two
moduli are `3/4` and `5/4`.
Not covered: necessity of the moment hypothesis for every root sequence (paper proof only).
Catalogue id: CP-37. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

open Filter Metric
open scoped Topology

/-- One root per volume, alternating between `2i` and `-2i`. -/
noncomputable def alternatingRoots (n : ℕ) : Fin 1 → ℂ := fun _ =>
  if Even n then 2 * Complex.I else -(2 * Complex.I)

private lemma alternatingRoots_partition (n : ℕ) (z : ℂ) :
    yangLeePartition (alternatingRoots n) z =
      1 - z / (if Even n then 2 * Complex.I else -(2 * Complex.I)) := by
  simp [yangLeePartition, alternatingRoots]

/-- CP-37.9 fails without convergence of the inverse-root moments. -/
theorem yangLee_moment_hypothesis_counterexample :
    (∀ n : ℕ, (0 : ℝ) ≤ 1 ∧ (1 : ℝ) * ((1 : ℕ) : ℝ) ≤ 1) ∧
      (∀ n j, 1 ≤ ‖alternatingRoots n j‖) ∧
      (∀ x : ℝ, Tendsto
        (fun n => (1 : ℝ) * Real.log ‖yangLeePartition (alternatingRoots n) (x : ℂ)‖) atTop
        (𝓝 (Real.log ‖1 - (x : ℂ) / (2 * Complex.I)‖))) ∧
      Complex.I / 2 ∈ ball (0 : ℂ) 1 ∧
      ¬ ∃ p : ℝ, Tendsto
        (fun n => (1 : ℝ) * Real.log ‖yangLeePartition (alternatingRoots n) (Complex.I / 2)‖)
        atTop (𝓝 p) := by
  refine ⟨fun _ => by norm_num, ?_, ?_, ?_, ?_⟩
  · intro n j
    unfold alternatingRoots
    split_ifs
    · rw [norm_mul, Complex.norm_I]
      norm_num
    · rw [norm_neg, norm_mul, Complex.norm_I]
      norm_num
  · intro x
    have hConj : ‖1 - (x : ℂ) / -(2 * Complex.I)‖ = ‖1 - (x : ℂ) / (2 * Complex.I)‖ := by
      have hStar : (starRingEnd ℂ) (1 - (x : ℂ) / (2 * Complex.I)) =
          1 - (x : ℂ) / -(2 * Complex.I) := by
        rw [map_sub, map_one, map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I,
          map_ofNat, mul_neg]
      rw [← hStar, RCLike.norm_conj]
    refine tendsto_const_nhds.congr fun n => ?_
    rw [alternatingRoots_partition, one_mul]
    split_ifs
    · rfl
    · rw [hConj]
  · rw [mem_ball_zero_iff, norm_div, Complex.norm_I]
    norm_num
  · rintro ⟨p, hp⟩
    have hTwo : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
      tendsto_atTop_mono (fun n => by omega) tendsto_id
    have hTwoOne : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
      tendsto_atTop_mono (fun n => by omega) tendsto_id
    have hQuarter : Complex.I / 2 / (2 * Complex.I) = 1 / 4 := by
      field_simp [Complex.I_ne_zero]
      norm_num
    have hEven (n : ℕ) :
        (1 : ℝ) * Real.log ‖yangLeePartition (alternatingRoots (2 * n)) (Complex.I / 2)‖ =
          Real.log (3 / 4) := by
      have hn : Even (2 * n) := even_two_mul n
      rw [alternatingRoots_partition, if_pos hn, hQuarter, one_mul,
        show (1 : ℂ) - 1 / 4 = ((3 / 4 : ℝ) : ℂ) by push_cast; norm_num, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
    have hOdd (n : ℕ) :
        (1 : ℝ) * Real.log ‖yangLeePartition (alternatingRoots (2 * n + 1)) (Complex.I / 2)‖ =
          Real.log (5 / 4) := by
      have hn : ¬ Even (2 * n + 1) := by
        rw [Nat.not_even_iff_odd]
        exact odd_two_mul_add_one n
      rw [alternatingRoots_partition, if_neg hn, div_neg, hQuarter, one_mul,
        show (1 : ℂ) - -(1 / 4) = ((5 / 4 : ℝ) : ℂ) by push_cast; norm_num, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
    have hFirst := hp.comp hTwo
    have hSecond := hp.comp hTwoOne
    have hFirstValue : p = Real.log (3 / 4) :=
      tendsto_nhds_unique hFirst (tendsto_const_nhds.congr fun n => (hEven n).symm)
    have hSecondValue : p = Real.log (5 / 4) :=
      tendsto_nhds_unique hSecond (tendsto_const_nhds.congr fun n => (hOdd n).symm)
    have hStrict : Real.log (3 / 4) < Real.log (5 / 4) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    linarith

end Coelestis.CriticalPhenomena
